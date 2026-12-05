module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.CaseOneBackward
public import Papers.arxiv_2011_14394.CaseTwoFigures
public import Papers.arxiv_2011_14394.CaseTwoNoOut
public import Papers.arxiv_2011_14394.CaseTwoSEqB2
public import Papers.arxiv_2011_14394.CaseTwoSLtB2
public import Papers.arxiv_2011_14394.CaseTwoSEqOneBack
public import Papers.arxiv_2011_14394.CaseTwoSEqOneFwd

/-!
# Theorem 4: Rosenfeld's Conjecture (Havet–Thomassé Theorem)

Assembles the base cases (`n ≤ 4`), the Simple Lemma and Rédei's theorem (`δ⁻(D) = 0`), Case 1
(`T₁ ⊉ x₁...x_i`), and all subcases and symmetry reductions of Case 2 (`T₁ ⊇ x₁...x_i`) to
prove Theorem 4 of Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's
Conjecture" (`arXiv:2011.14394v1`) under standard Lean axioms (`0` sorry, `0` megatheorems).

## Main declarations

- `Papers.arxiv_2011_14394.theorem_four_orientedPath`
- `Papers.arxiv_2011_14394.theorem_four`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, `Theorem 4`, L122–254):
  - `theorem_four_orientedPath`: full `orientedPath k dirs` version proved by induction via
    `BaseCases` (`n ≤ 4`), Rédei's theorem + `simple_lemma_part_one` (`δ⁻ = 0`),
    `CaseOneB1One` / `CaseOneBackward` (Case 1), and `CaseTwoA` / `CaseTwoNoOut` /
    `CaseTwoSEqB2` / `CaseTwoSLtB2` / `CaseTwoSEqOneBack` / `CaseTwoSEqOneFwd` /
    `CaseTwoFigures` (Case 2 and residual closures).
  - `theorem_four`: general `P.IsOrientedPath` theorem matching `Thesis.tex` L122–123.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

/-! ### Section 0: Local Cardinality, Regularity, Rédei, and Direction Helpers -/

section Helpers

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma card_inNeighborSet_eq' {V : Type*} [Fintype V] (D : Digraph V) (v : V)
    [Fintype ↑(D.inNeighborSet v)] : Fintype.card ↑(D.inNeighborSet v) = D.inDegree v := by
  classical
  rw [inDegree_eq_card_filter]
  exact Fintype.card_of_subtype (Finset.univ.filter fun u : V ↦ D.Adj u v) (by simp)

private lemma card_outNeighborSet_eq' {V : Type*} [Fintype V] (D : Digraph V) (v : V)
    [Fintype ↑(D.outNeighborSet v)] : Fintype.card ↑(D.outNeighborSet v) = D.outDegree v := by
  classical
  rw [outDegree_eq_card_filter]
  exact Fintype.card_of_subtype (Finset.univ.filter fun u : V ↦ D.Adj v u) (by simp)

private lemma inNeighborSet_disjoint_outNeighborSet {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (v : V) : Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hD.isOriented.not_adj_symm hx hy

private lemma inDegree_le_outDegree_of_min {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {v : V} (hv : D.inDegree v = D.minInDegree) :
    D.inDegree v ≤ D.outDegree v := by
  have : Nonempty V := ⟨v⟩
  have h1 := D.inDegree_le_maxInDegree v
  have h2 := hD.minInDegree_add_maxOutDegree
  have h3 := hD.outDegree_add_inDegree v
  omega

private lemma regular_of_eq_side {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {k i : ℕ} (hcard : Fintype.card V = k + 1)
    (hmax : D.maxInDegree ≤ D.maxOutDegree) (hmin : D.minInDegree = i)
    {v : V} (hv : D.inDegree v = i) (heq : i = k - i) :
    ∀ w : V, D.inDegree w = i ∧ D.outDegree w = i := by
  have : Nonempty V := ⟨v⟩
  have hminmax : D.minInDegree + D.maxOutDegree = Fintype.card V - 1 :=
    hD.minInDegree_add_maxOutDegree
  have hvsum := hD.outDegree_add_inDegree v
  have hmaxout : D.maxOutDegree = i := by omega
  intro w
  have hminw := D.minInDegree_le w
  have hmaxw := D.inDegree_le_maxInDegree w
  have hwsum := hD.outDegree_add_inDegree w
  omega

private lemma redei_hamiltonian_directedPath {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsTournament) {k : ℕ} (hk : k + 1 = Fintype.card V) (b : Bool) :
    (orientedPath k (directedDirs b k)).ContainsCopy D := by
  have htrue : (orientedPath k (directedDirs true k)).ContainsCopy D := by
    let v₀ : V := Classical.arbitrary V
    obtain ⟨C, hCsink, _⟩ := D.exists_isSink_le (D.toSCC v₀)
    have huniv : {w : V | D.toSCC w ≤ C} = Set.univ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases hD.scc_le_total (D.toSCC w) C with hle | hge
      · exact hle
      · exact le_of_eq (hCsink.eq_of_le hge)
    obtain ⟨x, hx⟩ := C.carrier_nonempty
    obtain ⟨m, f, hm, _, _⟩ := scc_initial_segment_directedPath_ending hD C hx
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hm
    exact ⟨orientedPathCast (by omega) (fun _ ↦ by simp) f⟩
  cases b
  · rw [show (false : Bool) = !true from rfl, ← reverseDirs_directedDirs true k,
      containsCopy_orientedPath_reverseDirs_iff]
    exact htrue
  · exact htrue

private lemma reverseDirs_val {k : ℕ} (dirs : Fin k → Bool) (j m : ℕ) (hj : j < k) (hm : m < k)
    (hsum : j + m + 1 = k) : reverseDirs dirs ⟨j, hj⟩ = !dirs ⟨m, hm⟩ := by
  rw [reverseDirs_apply]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

private lemma revFlipDirs_val {k : ℕ} (dirs : Fin k → Bool) (j m : ℕ) (hj : j < k) (hm : m < k)
    (hsum : j + m + 1 = k) : revFlipDirs dirs ⟨j, hj⟩ = dirs ⟨m, hm⟩ := by
  rw [revFlipDirs_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

private lemma antidirected_slice_eval {k a : ℕ} {dirs : Fin k → Bool}
    (hak : a < k) (hda : dirs ⟨a, hak⟩ = true)
    (had : (orientedPath (k - a) (sliceDirs dirs a k le_rfl)).IsAntiDirected) :
    ∀ (j : ℕ), a ≤ j → ∀ (hjk : j < k),
      dirs ⟨j, hjk⟩ = decide ((j - a) % 2 = 0) := by
  rw [isAntiDirected_orientedPath_iff_eq_altDirs] at had
  have hseq : sliceDirs dirs a k le_rfl = altDirs true (k - a) := by
    rcases had with ht | hf
    · exact ht
    · exfalso
      have h0 := congrFun hf ⟨0, by omega⟩
      simp only [sliceDirs_apply, Nat.add_zero, altDirs_apply, Nat.zero_mod, ↓reduceIte] at h0
      have h0' : dirs ⟨a, hak⟩ = false := by simpa using h0
      rw [hda] at h0'
      exact Bool.false_ne_true h0'.symm
  intro j hja hjk
  have hj := congrFun hseq ⟨j - a, by omega⟩
  simp only [sliceDirs_apply, altDirs_apply] at hj
  rw [show (⟨a + (j - a), by omega⟩ : Fin k) = ⟨j, hjk⟩ from
    Fin.ext (by dsimp; exact Nat.add_sub_of_le hja)] at hj
  rw [hj]
  by_cases hev : (j - a) % 2 = 0 <;> simp [hev]

private lemma sliceDirs_directedDirs_true_eval {k a : ℕ} {dirs : Fin k → Bool} (hkk : k ≤ k)
    (hs : sliceDirs dirs a k hkk = directedDirs true (k - a)) :
    ∀ (j : ℕ), a ≤ j → ∀ (hjk : j < k), dirs ⟨j, hjk⟩ = true := by
  intro j hja hjk
  have hj := congrFun hs ⟨j - a, by omega⟩
  simp only [sliceDirs_apply, directedDirs_apply] at hj
  rwa [show (⟨a + (j - a), by omega⟩ : Fin k) = ⟨j, hjk⟩ from
    Fin.ext (by dsimp; exact Nat.add_sub_of_le hja)] at hj

private lemma firstBlockLen_eq_one_of_true_false {k i : ℕ} {dirs : Fin k → Bool}
    (hi : i < k) (hi1 : i + 1 < k) (ht : dirs ⟨i, hi⟩ = true) (hf : dirs ⟨i + 1, hi1⟩ = false) :
    firstBlockLen dirs i = 1 := by
  rw [firstBlockLen_of_true dirs hi ht, firstBlockLen_of_false dirs hi1 hf]

private lemma two_le_firstBlockLen_of_true_true {k i : ℕ} {dirs : Fin k → Bool}
    (hi : i < k) (hi1 : i + 1 < k) (ht0 : dirs ⟨i, hi⟩ = true) (ht1 : dirs ⟨i + 1, hi1⟩ = true) :
    2 ≤ firstBlockLen dirs i := by
  rw [firstBlockLen_of_true dirs hi ht0, firstBlockLen_of_true dirs hi1 ht1]
  omega

private lemma exists_iso_cycThree_of_grunbaum_card3 {W : Type*} [Fintype W] {E : Digraph W}
    (hcard : Fintype.card W = 3) (hex : E.IsGrunbaumException) :
    Nonempty (E.Iso cycTournamentFinThree) := by
  rw [isGrunbaumException_iff] at hex
  rcases hex with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h7, _⟩
  · exact h
  · omega
  · omega

private lemma grunbaum_transfer_fintype {α : Type*} {E : Digraph α}
    (inst₁ inst₂ : Fintype α) (h : @Digraph.IsGrunbaumException α inst₁ E) :
    @Digraph.IsGrunbaumException α inst₂ E := by
  rw [Subsingleton.elim inst₂ inst₁]
  exact h

private lemma not_grunbaum_and_anti_reverse {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected)) :
    ¬ (D.reverse.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected) := by
  rw [isGrunbaumException_reverse_iff]; exact hnot

private lemma not_grunbaum_and_anti_reverseDirs {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected)) :
    ¬ (D.IsGrunbaumException ∧ (orientedPath k (reverseDirs dirs)).IsAntiDirected) := by
  rw [isAntiDirected_orientedPath_reverseDirs_iff]; exact hnot

private lemma not_grunbaum_and_anti_flipDirs {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected)) :
    ¬ (D.IsGrunbaumException ∧ (orientedPath k (flipDirs dirs)).IsAntiDirected) := by
  rw [isAntiDirected_orientedPath_flipDirs_iff]; exact hnot

private lemma not_grunbaum_and_anti_revFlipDirs {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected)) :
    ¬ (D.IsGrunbaumException ∧ (orientedPath k (revFlipDirs dirs)).IsAntiDirected) := by
  rw [isAntiDirected_orientedPath_revFlipDirs_iff]; exact hnot

end Helpers

/-! ### Section 1: Residual Outcome Type and Core Dispatcher (`solve_oriented_or_residual`) -/

section CoreDispatcher

private structure NoOutRes {k : ℕ} (dirs : Fin k → Bool) (i : ℕ) : Prop where
  hb1 : firstBlockLen dirs (i - 1) = 1
  hk4 : 4 ≤ k
  hcases :
    (i = 1 ∧ sliceDirs dirs 2 k (by omega) = directedDirs true (k - 2)) ∨
    (i = 2 ∧
      ((∃ hk6 : k = 6,
          (hk6 ▸ dirs : Fin 6 → Bool) = ![false, true, false, true, false, false]) ∨
        (5 ≤ k ∧ dirs ⟨0, by omega⟩ = false ∧ dirs ⟨1, by omega⟩ = true ∧
          dirs ⟨2, by omega⟩ = false ∧
          sliceDirs dirs 3 k (by omega) = directedDirs true (k - 3))))

private structure TFourPlusRes {V : Type*} (D : Digraph V) {k : ℕ} (dirs : Fin k → Bool)
    (i : ℕ) (v : V) : Prop where
  hb1 : firstBlockLen dirs (i - 1) = 1
  hb2 : firstBlockLen (flipDirs dirs) i = 1
  hb3 : firstBlockLen dirs (i + 1) = 2
  hi2 : 2 ≤ i
  hi2_lt : i - 2 < k
  hback : dirs ⟨i - 2, hi2_lt⟩ = false
  hT2 : IsTFourPlus (D.induce (D.outNeighborSet v))
  hdata : ∃ (hi_le : i - 1 ≤ k)
      (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
        (D.induce (D.inNeighborSet v)))
      (s₀ : V),
    s₀ ∈ D.outNeighborSet v ∧
    (∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj s₀ y) ∧
    (∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj y (f₁ (Fin.last (i - 1))).1) ∧
    (∀ y ∈ D.outNeighborSet v \ {s₀}, ∃ h : i - 2 < (i - 1) + 1, D.Adj y (f₁ ⟨i - 2, h⟩).1)

private structure SEqOneFwdRes {V : Type*} (D : Digraph V) {k : ℕ} (dirs : Fin k → Bool)
    (i : ℕ) (v : V) : Prop where
  hb1 : firstBlockLen dirs (i - 1) = 1
  hb2 : firstBlockLen (flipDirs dirs) i = 2
  hfwd : i = 1 ∨ ∃ h : i - 2 < k, dirs ⟨i - 2, h⟩ = true
  hi2_lt : i + 2 < k
  hdi2 : dirs ⟨i + 2, hi2_lt⟩ = true
  had_tail : (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).IsAntiDirected
  hdata : ∃ (u₁ : V) (_ : u₁ ∈ D.outNeighborSet v)
      (_ : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
      (_ : ∃ _ : Fintype ↑(D.outNeighborSet v \ {u₁}),
        (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException)
      (hi_le : i - 1 ≤ k),
    ∀ (g : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
        (D.induce (D.inNeighborSet v))),
      ∀ w ∈ D.outNeighborSet v \ {u₁}, ¬ D.Adj (g (Fin.last (i - 1))).1 w

private inductive OrientedOutcome {V : Type*} (D : Digraph V) {k : ℕ}
    (dirs : Fin k → Bool) (i : ℕ) (v : V) : Prop
  | found (h : (orientedPath k dirs).ContainsCopy D)
  | noOut (r : NoOutRes dirs i)
  | tFourPlus (r : TFourPlusRes D dirs i v)
  | sEqOneFwd (r : SEqOneFwdRes D dirs i v)

private lemma solve_of_initial_seg {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) (hi_le : i - 1 ≤ k)
    {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 1)
    {I : Set V} {s : ℕ} (q : (orientedPath (s - 1) (directedDirs true (s - 1))).Copy D)
    (hI_sub : I ⊆ D.outNeighborSet v) (hI_card : I.ncard = s) (hs1 : 1 ≤ s)
    (hq_range : Set.range q = I)
    (hq_last : D.Adj (f₁ (Fin.last (i - 1))).1 (q (Fin.last (s - 1))))
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ I, D.Adj y (f₁ (Fin.last (i - 1))).1)
    (hs_ge : 2 ≤ s ∨ s = firstBlockLen (flipDirs dirs) i) :
    (orientedPath k dirs).ContainsCopy D ∨ TFourPlusRes D dirs i v := by
  by_cases hgt : firstBlockLen (flipDirs dirs) i < s
  · exact .inl (case_two_s_gt_b2 ih hD hcard hn5 hk dirs hmin hi1 hi_le hv f₁ hb1 q
      hI_sub hI_card hs1 hq_range hq_last hgt)
  · by_cases heq : s = firstBlockLen (flipDirs dirs) i
    · rcases case_two_s_eq_b2_or_tFourPlus_residual ih hD hcard hn5 hk dirs hmin hi1 hi_le hv
        f₁ hb1 q hI_sub hI_card hs1 hq_range hq_last hI_dom hR_dom heq with
        hc | ⟨hs_eq1, hb2_eq1, hb3_eq2, hi2, ⟨hi2_lt, hback⟩, hT2, hR_prev⟩
      · exact .inl hc
      · have hI_singleton : I = {q 0} := by
          rw [← hq_range]; ext z
          refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hz ↦ ⟨0, by rw [hz]⟩⟩
          rw [show t = 0 from Fin.ext (by have := t.isLt; omega)] at ht
          exact ht.symm
        have hq0_mem : q 0 ∈ D.outNeighborSet v :=
          hI_sub (hI_singleton ▸ Set.mem_singleton (q 0))
        exact .inr ⟨hb1, hb2_eq1, hb3_eq2, hi2, hi2_lt, hback, hT2,
          ⟨hi_le, f₁, q 0, hq0_mem,
            (fun y hy ↦ hI_dom (q 0) (hI_singleton ▸ Set.mem_singleton _) y
              ⟨hy.1, by rw [hI_singleton]; exact hy.2⟩),
            (fun y hy ↦ hR_dom y ⟨hy.1, by rw [hI_singleton]; exact hy.2⟩),
            (fun y hy ↦ hR_prev y ⟨hy.1, by rw [hI_singleton]; exact hy.2⟩)⟩⟩
    · have hs2 : 2 ≤ s := hs_ge.resolve_right heq
      have hlt : s < firstBlockLen (flipDirs dirs) i := by omega
      exact .inl (case_two_s_lt_b2_of_s_ge_two ih hD hcard hk dirs hi1 hi_le hv
        f₁ hb1 q hI_sub hI_card hs2 hq_range hq_last hI_dom hR_dom hlt)

private lemma solve_oriented_or_residual {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (hi_lt : i - 1 < k) (hxi : dirs ⟨i - 1, hi_lt⟩ = true) :
    OrientedOutcome D dirs i v := by
  classical
  have hi_le : i - 1 ≤ k := Nat.le_of_lt hi_lt
  have hi_le_out : i ≤ k - i := by
    have hle := inDegree_le_outDegree_of_min hD hmax (hv.trans hmin.symm)
    have := hD.outDegree_add_inDegree v
    omega
  have hmax_rev : D.reverse.maxOutDegree ≤ D.maxOutDegree := by
    rwa [maxOutDegree_reverse]
  by_cases hcase1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).ContainsCopy
      (D.induce (D.inNeighborSet v))
  · obtain ⟨f₁⟩ := hcase1
    by_cases hb1_ge2 : 2 ≤ firstBlockLen dirs (i - 1)
    · exact .found (case_two_b1_ge_two ih hD hcard hn5 hk dirs hmax hmin hi1 hi_le hv f₁ hb1_ge2)
    · have hb1_pos : 1 ≤ firstBlockLen dirs (i - 1) := one_le_firstBlockLen dirs hi_lt hxi
      have hb1 : firstBlockLen dirs (i - 1) = 1 := by omega
      by_cases hno_out : ∀ (g : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
          (D.induce (D.inNeighborSet v))),
          ∀ w ∈ D.outNeighborSet v, D.Adj w (g (Fin.last (i - 1))).1
      · rcases case_two_no_out_or_symmetry ih hD hcard hn5 hk dirs hnot hmax hmin hi1 hi_le hv
            f₁ hb1 hno_out with hc | hres
        · exact .found hc
        · exact .noOut ⟨hb1, by omega, hres⟩
      · push Not at hno_out
        obtain ⟨f₁', w, hw_S2, hnw⟩ := hno_out
        have hne_w : (f₁' (Fin.last (i - 1))).1 ≠ w := fun h ↦
          Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v)
            (f₁' (Fin.last (i - 1))).2 (h ▸ hw_S2)
        have hreach1 : D.Adj (f₁' (Fin.last (i - 1))).1 w := (hD.adj_or_adj hne_w).resolve_right hnw
        have hw_not_S2 : (f₁' (Fin.last (i - 1))).1 ∉ D.outNeighborSet v := fun h ↦
          Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v)
            (f₁' (Fin.last (i - 1))).2 h
        obtain ⟨I, s, q, hI_sub, hI_card, hs1, hq_range, hq_last, hI_dom, hR_dom⟩ :=
          exists_directedPath_initial_segment_ending_in_out hD hw_not_S2 ⟨w, hw_S2, hreach1⟩
        have hd_i : dirs ⟨i, by omega⟩ = false := by
          have hsp := (firstBlockLen_spec dirs (i - 1)).2 (by omega)
          simpa [hb1, Nat.sub_add_cancel hi1] using hsp
        have hb2_pos : 1 ≤ firstBlockLen (flipDirs dirs) i :=
          one_le_firstBlockLen (flipDirs dirs) (by omega) (by simp [hd_i])
        by_cases hs_ge : 2 ≤ s ∨ s = firstBlockLen (flipDirs dirs) i
        · rcases solve_of_initial_seg ih hD hcard hn5 hk dirs hmin hi1 hi_le hv f₁' hb1 q
              hI_sub hI_card hs1 hq_range hq_last hI_dom hR_dom hs_ge with hc | ht4
          · exact .found hc
          · exact .tFourPlus ht4
        · have hs_eq1 : s = 1 := by omega
          have hb2_ge2 : 2 ≤ firstBlockLen (flipDirs dirs) i := by omega
          have hI_singleton : I = {q 0} := by
            rw [← hq_range]; ext z
            refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hz ↦ ⟨0, by rw [hz]⟩⟩
            rw [show t = 0 from Fin.ext (by have := t.isLt; omega)] at ht
            exact ht.symm
          let u₁ : V := q 0
          have hu₁ : u₁ ∈ D.outNeighborSet v := hI_sub (hI_singleton ▸ Set.mem_singleton u₁)
          have hvi_u1 : D.Adj (f₁' (Fin.last (i - 1))).1 u₁ := by
            rw [show u₁ = q (Fin.last (s - 1)) from by
              simp only [u₁]; congr 1; exact Fin.ext (by simp [hs_eq1])]
            exact hq_last
          have hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y := fun y hy ↦
            hI_dom u₁ (hI_singleton ▸ Set.mem_singleton u₁) y
              ⟨hy.1, by rw [hI_singleton]; exact hy.2⟩
          have hR_dom' : ∀ y ∈ D.outNeighborSet v \ {u₁},
              D.Adj y (f₁' (Fin.last (i - 1))).1 := fun y hy ↦
            hR_dom y ⟨hy.1, by rw [hI_singleton]; exact hy.2⟩
          by_cases hreach2 : ∃ (g : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
              (D.induce (D.inNeighborSet v))),
              ∃ w' ∈ D.outNeighborSet v \ {u₁}, D.Adj (g (Fin.last (i - 1))).1 w'
          · obtain ⟨g, w', hw'_R, hgw'⟩ := hreach2
            have hg_not_S2 : (g (Fin.last (i - 1))).1 ∉ D.outNeighborSet v := fun h ↦
              Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v)
                (g (Fin.last (i - 1))).2 h
            obtain ⟨I', s', q', hI'_sub, hI'_card, hs'1, hq'_range, hq'_last, hI'_dom, hR'_dom⟩ :=
              exists_directedPath_initial_segment_ending_in_out hD hg_not_S2 ⟨w', hw'_R.1, hgw'⟩
            have hw'_I' : w' ∈ I' := by
              by_contra hwnot
              exact hD.isOriented.not_adj_symm hgw' (hR'_dom w' ⟨hw'_R.1, hwnot⟩)
            have hu₁_I' : u₁ ∈ I' := by
              by_contra hunot
              exact hD.isOriented.not_adj_symm (hu₁_dom w' hw'_R)
                (hI'_dom w' hw'_I' u₁ ⟨hu₁, hunot⟩)
            have hs'2 : 2 ≤ s' := by
              have hsub2 : ({u₁, w'} : Set V) ⊆ I' := fun z hz ↦ by
                rcases hz with rfl | rfl; exacts [hu₁_I', hw'_I']
              have hle2 := Set.ncard_le_ncard hsub2 (Set.toFinite I')
              rw [Set.ncard_pair (Ne.symm hw'_R.2), hI'_card] at hle2
              exact hle2
            rcases solve_of_initial_seg ih hD hcard hn5 hk dirs hmin hi1 hi_le hv g hb1 q'
                hI'_sub hI'_card hs'1 hq'_range hq'_last hI'_dom hR'_dom (.inl hs'2) with
              hc | ht4
            · exact .found hc
            · exfalso; have hb2_eq1 := ht4.hb2; omega
          · have hno_reach2 : ∀ (g : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
                (D.induce (D.inNeighborSet v))),
                ∀ w' ∈ D.outNeighborSet v \ {u₁}, ¬ D.Adj (g (Fin.last (i - 1))).1 w' :=
              fun g w' hw' h ↦ hreach2 ⟨g, w', hw', h⟩
            by_cases hback : 2 ≤ i ∧ ∃ h : i - 2 < k, dirs ⟨i - 2, h⟩ = false
            · obtain ⟨hi2, _, hd_i2⟩ := hback
              exact .found (case_two_s_eq_one_backward ih hD hcard hk dirs hmax hmin hi2 hi_le
                hv f₁' hb1 hd_i2 hu₁ hvi_u1 hu₁_dom hR_dom' hb2_ge2
                (fun g ⟨w', hw', hgw'⟩ ↦ (hno_reach2 g w' hw' hgw').elim))
            · have hfwd : i = 1 ∨ ∃ h : i - 2 < k, dirs ⟨i - 2, h⟩ = true := by
                rcases eq_or_lt_of_le hi1 with rfl | hi2
                · exact .inl rfl
                · refine .inr ⟨by omega, ?_⟩
                  cases hd2 : dirs ⟨i - 2, by omega⟩
                  · exact (hback ⟨hi2, by omega, hd2⟩).elim
                  · rfl
              rcases case_two_s_eq_one_forward_or_residual ih hD hcard hn5 hk dirs hmin hi1 hi_le
                  hv f₁' hb1 hfwd hu₁ hvi_u1 hu₁_dom hR_dom' hb2_ge2 with
                hc | ⟨hb2_eq2, hex_R, hi2_lt, hdi2, had_tail⟩
              · exact .found hc
              · exact .sEqOneFwd ⟨hb1, hb2_eq2, hfwd, hi2_lt, hdi2, had_tail,
                  ⟨u₁, hu₁, hu₁_dom, hex_R, hi_le, hno_reach2⟩⟩
  · by_cases hb1_ge3 : 3 ≤ firstBlockLen dirs (i - 1)
    · exact .found (case_one_b1_ge_three ih hD hcard hk dirs hmax_rev hmin hi1 hv hi_le hcase1
        hb1_ge3)
    · obtain ⟨hex1, _⟩ :=
        caseOne_prefix_antiDirected_and_grunbaum ih hD hcard hk dirs hv hi1 hi_le hcase1
      have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq', hv]
      have hi3 : 3 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
      cases hback : dirs ⟨i - 2, by omega⟩
      · have hb1_pos : 1 ≤ firstBlockLen dirs (i - 1) := one_le_firstBlockLen dirs hi_lt hxi
        have hb1_cases : firstBlockLen dirs (i - 1) = 1 ∨ firstBlockLen dirs (i - 1) = 2 := by
          omega
        rcases hb1_cases with hb1_1 | hb1_2
        · exact .found (case_one_b1_eq_one_backward ih hD hcard hk dirs hnot hmax_rev hmin hi1 hv
            hi_lt hxi hcase1 hb1_1 hback)
        · exact .found (case_one_b1_eq_two_backward ih hD hcard hk dirs hnot hmax_rev hmin hi1 hv
            hi_lt hxi hcase1 hb1_2 hback)
      · exact .found (case_one_forward ih hD hcard hk dirs hnot hmax_rev hmin hi1 hv hi_lt hxi
          hcase1 hback)

end CoreDispatcher

/-! ### Section 2: Closing Each of the Three Residuals Without Circularity -/

section CloseResiduals

private lemma close_noOut_residual {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (r : NoOutRes dirs i) :
    (orientedPath k dirs).ContainsCopy D := by
  have hk4 := r.hk4
  rcases r.hcases with ⟨rfl, htail⟩ | ⟨rfl, h1b | h1c⟩
  · let dirs' := revFlipDirs dirs
    have ht_km1 : dirs ⟨k - 1, by omega⟩ = true :=
      sliceDirs_directedDirs_true_eval (by omega) htail (k - 1) (by omega) (by omega)
    have ht_km2 : dirs ⟨k - 2, by omega⟩ = true :=
      sliceDirs_directedDirs_true_eval (by omega) htail (k - 2) (by omega) (by omega)
    have h0' : dirs' ⟨0, by omega⟩ = true := by
      change revFlipDirs dirs ⟨0, by omega⟩ = true
      rw [revFlipDirs_val dirs 0 (k - 1) (by omega) (by omega) (by omega)]; exact ht_km1
    have h1' : dirs' ⟨1, by omega⟩ = true := by
      change revFlipDirs dirs ⟨1, by omega⟩ = true
      rw [revFlipDirs_val dirs 1 (k - 2) (by omega) (by omega) (by omega)]; exact ht_km2
    have hb1' : 2 ≤ firstBlockLen dirs' (1 - 1) :=
      two_le_firstBlockLen_of_true_true (by omega) (by omega) h0' h1'
    rw [← containsCopy_orientedPath_revFlipDirs_iff hD dirs]
    rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs'
        (not_grunbaum_and_anti_revFlipDirs hnot) hmax hmin hi1 hv (by omega) h0' with
      hc | hno | ht4 | hsf
    · exact hc
    · exfalso; have := hno.hb1; omega
    · exfalso; have := ht4.hb1; omega
    · exfalso; have := hsf.hb1; omega
  · obtain ⟨rfl, hdir6⟩ := h1b
    let dirs' := reverseDirs dirs
    have h0' : dirs' 0 = true := by simp [dirs', reverseDirs_apply, hdir6]
    have h1' : dirs' 1 = true := by simp [dirs', reverseDirs_apply, hdir6]
    have h2' : dirs' 2 = false := by simp [dirs', reverseDirs_apply, hdir6]
    have h3' : dirs' 3 = true := by simp [dirs', reverseDirs_apply, hdir6]
    have hb2' : firstBlockLen (flipDirs dirs') 2 = 1 :=
      firstBlockLen_eq_one_of_true_false (by omega) (by omega)
        (by rw [flipDirs_apply]; exact congrArg Bool.not h2')
        (by rw [flipDirs_apply]; exact congrArg Bool.not h3')
    rw [← containsCopy_orientedPath_reverseDirs_iff D dirs]
    rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs'
        (not_grunbaum_and_anti_reverseDirs hnot) hmax hmin hi1 hv (by omega) h1' with
      hc | hno | ht4 | hsf
    · exact hc
    · exfalso
      rcases hno.hcases with ⟨h1, _⟩ | ⟨_, ⟨hk6', hdir'⟩ | ⟨_, h0f, _⟩⟩
      · omega
      · have h0f' : dirs' 0 = false := by simpa using congrFun hdir' 0
        rw [h0'] at h0f'; exact Bool.false_ne_true h0f'.symm
      · change dirs' 0 = false at h0f
        rw [h0'] at h0f; exact Bool.false_ne_true h0f.symm
    · exfalso
      have hback' := ht4.hback
      rw [show (⟨2 - 2, ht4.hi2_lt⟩ : Fin 6) = 0 from rfl, h0'] at hback'
      exact Bool.false_ne_true hback'.symm
    · exfalso; have := hsf.hb2; omega
  · obtain ⟨hk5, _, hd1, hd2, htail⟩ := h1c
    let dirs' := revFlipDirs dirs
    have ht_km1 : dirs ⟨k - 1, by omega⟩ = true :=
      sliceDirs_directedDirs_true_eval (by omega) htail (k - 1) (by omega) (by omega)
    have ht_km2 : dirs ⟨k - 2, by omega⟩ = true :=
      sliceDirs_directedDirs_true_eval (by omega) htail (k - 2) (by omega) (by omega)
    have h0' : dirs' ⟨0, by omega⟩ = true := by
      change revFlipDirs dirs ⟨0, by omega⟩ = true
      rw [revFlipDirs_val dirs 0 (k - 1) (by omega) (by omega) (by omega)]; exact ht_km1
    have h1' : dirs' ⟨1, by omega⟩ = true := by
      change revFlipDirs dirs ⟨1, by omega⟩ = true
      rw [revFlipDirs_val dirs 1 (k - 2) (by omega) (by omega) (by omega)]; exact ht_km2
    rw [← containsCopy_orientedPath_revFlipDirs_iff hD dirs]
    by_cases hk6 : 6 ≤ k
    · have ht_km3 : dirs ⟨k - 3, by omega⟩ = true :=
        sliceDirs_directedDirs_true_eval (by omega) htail (k - 3) (by omega) (by omega)
      have h2' : dirs' ⟨2, by omega⟩ = true := by
        change revFlipDirs dirs ⟨2, by omega⟩ = true
        rw [revFlipDirs_val dirs 2 (k - 3) (by omega) (by omega) (by omega)]; exact ht_km3
      have hb1' : 2 ≤ firstBlockLen dirs' (2 - 1) :=
        two_le_firstBlockLen_of_true_true (by omega) (by omega) h1' h2'
      rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs'
          (not_grunbaum_and_anti_revFlipDirs hnot) hmax hmin hi1 hv (by omega) h1' with
        hc | hno | ht4 | hsf
      · exact hc
      · exfalso; have := hno.hb1; omega
      · exfalso; have := ht4.hb1; omega
      · exfalso; have := hsf.hb1; omega
    · have hk_eq5 : k = 5 := by omega
      subst hk_eq5
      have h2' : dirs' ⟨2, by omega⟩ = false := by
        change revFlipDirs dirs ⟨2, by omega⟩ = false
        rw [revFlipDirs_val dirs 2 2 (by omega) (by omega) (by omega)]; exact hd2
      have h3' : dirs' ⟨3, by omega⟩ = true := by
        change revFlipDirs dirs ⟨3, by omega⟩ = true
        rw [revFlipDirs_val dirs 3 1 (by omega) (by omega) (by omega)]; exact hd1
      have hb2' : firstBlockLen (flipDirs dirs') 2 = 1 :=
        firstBlockLen_eq_one_of_true_false (by omega) (by omega)
          (by rw [flipDirs_apply]; exact congrArg Bool.not h2')
          (by rw [flipDirs_apply]; exact congrArg Bool.not h3')
      rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs'
          (not_grunbaum_and_anti_revFlipDirs hnot) hmax hmin hi1 hv (by omega) h1' with
        hc | hno | ht4 | hsf
      · exact hc
      · exfalso
        rcases hno.hcases with ⟨h1, _⟩ | ⟨_, ⟨hk6', _⟩ | ⟨_, h0f, _⟩⟩
        · omega
        · omega
        · rw [h0'] at h0f; exact Bool.false_ne_true h0f.symm
      · exfalso
        have hback' := ht4.hback
        rw [show (⟨2 - 2, ht4.hi2_lt⟩ : Fin 5) = ⟨0, by omega⟩ from rfl, h0'] at hback'
        exact Bool.false_ne_true hback'.symm
      · exfalso; have := hsf.hb2; omega

private lemma close_tFourPlus_card4 {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    (hk : 8 + 1 = n) (dirs : Fin 8 → Bool)
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath 8 dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) (hmin : D.minInDegree = 4)
    {v : V} (hv : D.inDegree v = 4) (hv_out : D.outDegree v = 4)
    (hT2 : IsTFourPlus (D.induce (D.outNeighborSet v)))
    (f₁ : (orientedPath 3 (sliceDirs dirs 0 3 (by omega))).Copy (D.induce (D.inNeighborSet v)))
    (s₀ : V) (hs₀ : s₀ ∈ D.outNeighborSet v)
    (hs₀_src : ∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj s₀ y)
    (hR_dom_prev : ∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj y (f₁ 2).1)
    (hd2 : dirs 2 = false) (hd3 : dirs 3 = true) (hd4 : dirs 4 = false)
    (hd5 : dirs 5 = true) (hd6 : dirs 6 = true) (hd7 : dirs 7 = false) :
    (orientedPath 8 dirs).ContainsCopy D := by
  by_cases hfig3 : IsTFourPlus (D.induce (D.inNeighborSet v)).reverse ∧
      dirs = ![true, false, false, true, false, true, true, false]
  · exact case_two_tFourPlus_card4_figure3 hD dirs hv f₁ hfig3.1 hT2 hs₀ hs₀_src hR_dom_prev hfig3.2
  · have : Nonempty V := ⟨v⟩
    have hreg : ∀ w : V, D.inDegree w = 4 ∧ D.outDegree w = 4 :=
      regular_of_eq_side hD (k := 8) (by omega) hmax hmin hv rfl
    have hmax_in4 : D.maxInDegree = 4 :=
      (maxInDegree_le_iff.mpr fun w ↦ (hreg w).1.le).antisymm (hv ▸ D.inDegree_le_maxInDegree v)
    have hmax_rev : D.reverse.maxInDegree ≤ D.reverse.maxOutDegree := by
      rw [maxInDegree_reverse, maxOutDegree_reverse]
      have := hD.minInDegree_add_maxOutDegree (V := V)
      omega
    have hmin_rev : D.reverse.minInDegree = 4 := by
      rw [minInDegree_reverse]
      have := hD.minOutDegree_add_maxInDegree (V := V)
      omega
    have hv_rev : D.reverse.inDegree v = 4 := by simpa [inDegree_reverse] using hv_out
    let dirs' := reverseDirs dirs
    have h3' : dirs' 3 = true := by
      change reverseDirs dirs ⟨3, by omega⟩ = true
      rw [reverseDirs_val dirs 3 4 (by omega) (by omega) (by omega),
        show (⟨4, by omega⟩ : Fin 8) = 4 from rfl, hd4]; rfl
    have h4' : dirs' 4 = false := by
      change reverseDirs dirs ⟨4, by omega⟩ = false
      rw [reverseDirs_val dirs 4 3 (by omega) (by omega) (by omega),
        show (⟨3, by omega⟩ : Fin 8) = 3 from rfl, hd3]; rfl
    have h5' : dirs' 5 = true := by
      change reverseDirs dirs ⟨5, by omega⟩ = true
      rw [reverseDirs_val dirs 5 2 (by omega) (by omega) (by omega),
        show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, hd2]; rfl
    have hb2' : firstBlockLen (flipDirs dirs') 4 = 1 :=
      firstBlockLen_eq_one_of_true_false (by omega) (by omega)
        (by rw [flipDirs_apply]; exact congrArg Bool.not h4')
        (by rw [flipDirs_apply]; exact congrArg Bool.not h5')
    rw [← hD.containsCopy_orientedPath_reverse_iff dirs,
      ← containsCopy_orientedPath_reverseDirs_iff D.reverse dirs]
    rcases solve_oriented_or_residual ih (isTournament_reverse_iff.mpr hD) hcard hn5 hk dirs'
        (not_grunbaum_and_anti_reverseDirs (not_grunbaum_and_anti_reverse hnot))
        hmax_rev hmin_rev (by omega) hv_rev (by omega) h3' with
      hc | hno | ht4 | hsf
    · exact hc
    · exfalso; rcases hno.hcases with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    · exfalso; apply hfig3
      refine ⟨?_, ?_⟩
      · simpa [outNeighborSet_reverse, reverse_induce] using ht4.hT2
      · have h5lt : 5 + firstBlockLen dirs' 5 < 8 := by rw [ht4.hb3]; omega
        have h6' : dirs' 6 = true :=
          firstBlockLen_true_of_mem dirs' (i := 5) (j := 6) (by omega)
            (by rw [ht4.hb3]; omega) (by omega)
        have h7' : dirs' 7 = false := by
          have hsp := (firstBlockLen_spec dirs' 5).2 h5lt
          simpa [ht4.hb3] using hsp
        have hd0 : dirs 0 = true := by
          have h := reverseDirs_val dirs 7 0 (by omega) (by omega) (by omega)
          change dirs' 7 = !dirs 0 at h
          rw [h7'] at h; revert h; cases dirs 0 <;> simp
        have hd1 : dirs 1 = false := by
          have h := reverseDirs_val dirs 6 1 (by omega) (by omega) (by omega)
          change dirs' 6 = !dirs 1 at h
          rw [h6'] at h; revert h; cases dirs 1 <;> simp
        ext t; fin_cases t <;> simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    · exfalso; have := hsf.hb2; omega

private lemma close_tFourPlus_residual {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (hi_lt : i - 1 < k) (hxi : dirs ⟨i - 1, hi_lt⟩ = true)
    (r : TFourPlusRes D dirs i v) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  obtain ⟨hi_le, f₁, s₀, hs₀, hs₀_src, hR_dom_last, hR_dom_prev⟩ := r.hdata
  have hT2_card : Fintype.card ↑(D.outNeighborSet v) = 4 := by
    obtain ⟨φ⟩ := isTFourPlus_iff.mp r.hT2
    exact (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4)
  have hv_out : D.outDegree v = 4 := by rw [← card_outNeighborSet_eq', hT2_card]
  have hsum := hD.outDegree_add_inDegree v
  have hi_le_out := inDegree_le_outDegree_of_min hD hmax (hv.trans hmin.symm)
  have hk_eq : k = i + 4 := by omega
  have hdi : dirs ⟨i, by omega⟩ = false := by
    have hsp := (firstBlockLen_spec dirs (i - 1)).2 (by rw [r.hb1]; omega)
    simpa [r.hb1, Nat.sub_add_cancel hi1] using hsp
  have hdi1 : dirs ⟨i + 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i + 1) le_rfl (by rw [r.hb3]; omega) (by omega)
  have hdi2 : dirs ⟨i + 2, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i + 1) (by omega) (by rw [r.hb3]; omega) (by omega)
  have hdi3 : dirs ⟨i + 3, by omega⟩ = false := by
    have hsp := (firstBlockLen_spec dirs (i + 1)).2 (by rw [r.hb3]; omega)
    simpa [r.hb3, Nat.add_assoc] using hsp
  have hi2 := r.hi2
  have hi_cases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · have hk6 : k = 6 := by omega
    subst hk6
    let dirs' := revFlipDirs dirs
    have h1' : dirs' 1 = true := by
      change revFlipDirs dirs ⟨1, by omega⟩ = true
      rw [revFlipDirs_val dirs 1 4 (by omega) (by omega) (by omega)]; exact hdi2
    have h2' : dirs' 2 = true := by
      change revFlipDirs dirs ⟨2, by omega⟩ = true
      rw [revFlipDirs_val dirs 2 3 (by omega) (by omega) (by omega)]; exact hdi1
    have hb1' : 2 ≤ firstBlockLen dirs' (2 - 1) :=
      two_le_firstBlockLen_of_true_true (by omega) (by omega) h1' h2'
    rw [← containsCopy_orientedPath_revFlipDirs_iff hD dirs]
    rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs'
        (not_grunbaum_and_anti_revFlipDirs hnot) hmax hmin hi1 hv (by omega) h1' with
      hc | hno | ht4 | hsf
    · exact hc
    · exfalso; have := hno.hb1; omega
    · exfalso; have := ht4.hb1; omega
    · exfalso; have := hsf.hb1; omega
  · have hk7 : k = 7 := by omega
    subst hk7
    exact case_two_tFourPlus_card3_figures hD (by omega) dirs hmax hmin hv f₁ r.hT2 hs₀
      hs₀_src (fun y hy ↦ by simpa [Fin.last] using hR_dom_last y hy)
      (fun y hy ↦ (hR_dom_prev y hy).2) r.hback hxi hdi hdi1 hdi2 hdi3
  · have hk8 : k = 8 := by omega
    subst hk8
    exact close_tFourPlus_card4 ih hD hcard hn5 hk dirs hnot hmax hmin hv hv_out r.hT2 f₁
      s₀ hs₀ hs₀_src (fun y hy ↦ (hR_dom_prev y hy).2) r.hback hxi hdi hdi1 hdi2 hdi3

private lemma close_sEqOneFwd_3a {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (h3a : i = k - i - 1)
    (hdi : dirs ⟨i, by omega⟩ = false) (hdi1 : dirs ⟨i + 1, by omega⟩ = false) :
    (orientedPath k dirs).ContainsCopy D := by
  let dirs' := reverseDirs dirs
  have him1' : dirs' ⟨i - 1, by omega⟩ = true := by
    change reverseDirs dirs ⟨i - 1, by omega⟩ = true
    rw [reverseDirs_val dirs (i - 1) (i + 1) (by omega) (by omega) (by omega), hdi1]; rfl
  have hi' : dirs' ⟨i - 1 + 1, by omega⟩ = true := by
    change reverseDirs dirs ⟨i - 1 + 1, by omega⟩ = true
    rw [reverseDirs_val dirs (i - 1 + 1) i (by omega) (by omega) (by omega), hdi]; rfl
  have hb1' : 2 ≤ firstBlockLen dirs' (i - 1) :=
    two_le_firstBlockLen_of_true_true (by omega) (by omega) him1' hi'
  rw [← containsCopy_orientedPath_reverseDirs_iff D dirs]
  rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs'
      (not_grunbaum_and_anti_reverseDirs hnot) hmax hmin hi1 hv (by omega) him1' with
    hc | hno | ht4 | hsf
  · exact hc
  · exfalso; have := hno.hb1; omega
  · exfalso; have := ht4.hb1; omega
  · exfalso; have := hsf.hb1; omega

private lemma close_sEqOneFwd_3b {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (hi2 : 2 ≤ i) (h3b : i = k - i - 2)
    (hxi : dirs ⟨i - 1, by omega⟩ = true) (hdi : dirs ⟨i, by omega⟩ = false)
    (hdi1 : dirs ⟨i + 1, by omega⟩ = false) (hdi2 : dirs ⟨i + 2, by omega⟩ = true)
    (hdi3 : dirs ⟨i + 3, by omega⟩ = false) :
    (orientedPath k dirs).ContainsCopy D := by
  let dirs' := revFlipDirs dirs
  have him2' : dirs' ⟨i - 2, by omega⟩ = false := by
    change revFlipDirs dirs ⟨i - 2, by omega⟩ = false
    rw [revFlipDirs_val dirs (i - 2) (i + 3) (by omega) (by omega) (by omega)]; exact hdi3
  have him1' : dirs' ⟨i - 1, by omega⟩ = true := by
    change revFlipDirs dirs ⟨i - 1, by omega⟩ = true
    rw [revFlipDirs_val dirs (i - 1) (i + 2) (by omega) (by omega) (by omega)]; exact hdi2
  have hi' : dirs' ⟨i, by omega⟩ = false := by
    change revFlipDirs dirs ⟨i, by omega⟩ = false
    rw [revFlipDirs_val dirs i (i + 1) (by omega) (by omega) (by omega)]; exact hdi1
  have hip1' : dirs' ⟨i + 1, by omega⟩ = false := by
    change revFlipDirs dirs ⟨i + 1, by omega⟩ = false
    rw [revFlipDirs_val dirs (i + 1) i (by omega) (by omega) (by omega)]; exact hdi
  have hip2' : dirs' ⟨i + 2, by omega⟩ = true := by
    change revFlipDirs dirs ⟨i + 2, by omega⟩ = true
    rw [revFlipDirs_val dirs (i + 2) (i - 1) (by omega) (by omega) (by omega)]; exact hxi
  have hb2' : firstBlockLen (flipDirs dirs') i = 2 := by
    rw [firstBlockLen_of_true (flipDirs dirs') (by omega)
        (by rw [flipDirs_apply]; exact congrArg Bool.not hi'),
      firstBlockLen_of_true (flipDirs dirs') (by omega)
        (by rw [flipDirs_apply]; exact congrArg Bool.not hip1'),
      firstBlockLen_of_false (flipDirs dirs') (by omega)
        (by rw [flipDirs_apply]; exact congrArg Bool.not hip2')]
  rw [← containsCopy_orientedPath_revFlipDirs_iff hD dirs]
  rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs'
      (not_grunbaum_and_anti_revFlipDirs hnot) hmax hmin hi1 hv (by omega) him1' with
    hc | hno | ht4 | hsf
  · exact hc
  · exfalso
    rcases hno.hcases with ⟨h1, _⟩ | ⟨rfl, ⟨rfl, hdir6⟩ | ⟨_, _, _, _, htail3⟩⟩
    · omega
    · have h3t : dirs' 3 = true := by simpa using congrFun hdir6 3
      have h3f : dirs' 3 = false := hip1'
      rw [h3t] at h3f; exact Bool.false_ne_true h3f.symm
    · have h3t : dirs' ⟨3, by omega⟩ = true :=
        sliceDirs_directedDirs_true_eval (by omega) htail3 3 le_rfl (by omega)
      have h3f : dirs' ⟨3, by omega⟩ = false := hip1'
      rw [h3t] at h3f; exact Bool.false_ne_true h3f.symm
  · exfalso; have := ht4.hb2; omega
  · exfalso
    rcases hsf.hfwd with h1 | ⟨_, h2t⟩
    · omega
    · rw [him2'] at h2t; exact Bool.false_ne_true h2t

private lemma close_sEqOneFwd_3c_step {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs dirs' : Fin k → Bool}
    (hiff : (orientedPath k dirs').ContainsCopy D ↔ (orientedPath k dirs).ContainsCopy D)
    (hnot' : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs').IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (hv_out : D.outDegree v = k - i)
    (hR_sizes : k - i = 4 ∨ k - i = 6 ∨ k - i = 8)
    (h3c : i ≤ k - i - 3)
    (him1' : dirs' ⟨i - 1, by omega⟩ = true) (hi' : dirs' ⟨i, by omega⟩ = false)
    (hip1' : dirs' ⟨i + 1, by omega⟩ = true)
    (hi1_chk : i = 1 → dirs' ⟨k - 1, by omega⟩ = false)
    (hi2_chk : i = 2 → ∃ j : ℕ, 3 ≤ j ∧ ∃ hj : j < k, dirs' ⟨j, hj⟩ = false) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hb2' : firstBlockLen (flipDirs dirs') i = 1 :=
    firstBlockLen_eq_one_of_true_false (by omega) (by omega)
      (by rw [flipDirs_apply]; exact congrArg Bool.not hi')
      (by rw [flipDirs_apply]; exact congrArg Bool.not hip1')
  rw [← hiff]
  rcases solve_oriented_or_residual ih hD hcard hn5 hk dirs' hnot' hmax hmin hi1 hv
      (by omega) him1' with
    hc | hno | ht4 | hsf
  · exact hc
  · exfalso
    rcases hno.hcases with ⟨rfl, htail'⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨_, _, _, _, htail'⟩⟩
    · have hf := hi1_chk rfl
      have ht := sliceDirs_directedDirs_true_eval (by omega) htail' (k - 1) (by omega) (by omega)
      rw [ht] at hf; exact Bool.false_ne_true hf.symm
    · rcases hR_sizes with h | h | h <;> omega
    · obtain ⟨j, hj3, hj_lt, hjf⟩ := hi2_chk rfl
      have hjt := sliceDirs_directedDirs_true_eval (by omega) htail' j hj3 hj_lt
      rw [hjt] at hjf; exact Bool.false_ne_true hjf.symm
  · exfalso
    obtain ⟨φ⟩ := isTFourPlus_iff.mp ht4.hT2
    have hc4 : Fintype.card ↑(D.outNeighborSet v) = 4 :=
      (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4)
    have : k - i = 4 := by rw [← hv_out, ← card_outNeighborSet_eq', hc4]
    have := ht4.hi2
    omega
  · exfalso; have := hsf.hb2; omega

private lemma close_sEqOneFwd_3c {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (hv_out : D.outDegree v = k - i)
    (hR_sizes : k - i = 4 ∨ k - i = 6 ∨ k - i = 8) (h3c : i ≤ k - i - 3)
    (hxi : dirs ⟨i - 1, by omega⟩ = true) (hdi : dirs ⟨i, by omega⟩ = false)
    (htail_eval : ∀ (j : ℕ), i + 2 ≤ j → ∀ (hjk : j < k),
      dirs ⟨j, hjk⟩ = decide ((j - (i + 2)) % 2 = 0))
    (htail1_eval : ∀ (j : ℕ), i + 1 ≤ j → ∀ (hjk : j < k),
      dirs ⟨j, hjk⟩ = decide ((j - (i + 1)) % 2 = 1)) :
    (orientedPath k dirs).ContainsCopy D := by
  have hj2_lo : i + 1 ≤ k - i - 2 := by omega
  have hj0_hi : k - i < k := by omega
  have hstep1 : dirs ⟨k - i - 1, by omega⟩ ≠ dirs ⟨k - i, hj0_hi⟩ := by
    rw [htail1_eval (k - i - 1) (by omega) (by omega), htail1_eval (k - i) (by omega) hj0_hi]
    intro heq
    have hiff := eq_iff_iff.mp (congrArg (· = true) heq)
    simp only [decide_eq_true_eq] at hiff
    omega
  have hstep2 : dirs ⟨k - i - 2, by omega⟩ ≠ dirs ⟨k - i - 1, by omega⟩ := by
    rw [htail1_eval (k - i - 2) hj2_lo (by omega), htail1_eval (k - i - 1) (by omega) (by omega)]
    intro heq
    have hiff := eq_iff_iff.mp (congrArg (· = true) heq)
    simp only [decide_eq_true_eq] at hiff
    omega
  cases hrev_val : reverseDirs dirs ⟨i - 1, by omega⟩
  · have hj0_t : dirs ⟨k - i, hj0_hi⟩ = true := by
      have h := reverseDirs_val dirs (i - 1) (k - i) (by omega) hj0_hi (by omega)
      rw [hrev_val] at h
      cases h0v : dirs ⟨k - i, hj0_hi⟩
      · rw [h0v] at h; cases h
      · rfl
    have hj1_f : dirs ⟨k - i - 1, by omega⟩ = false := by
      cases h : dirs ⟨k - i - 1, by omega⟩
      · rfl
      · exfalso; exact hstep1 (h.trans hj0_t.symm)
    have hj2_t : dirs ⟨k - i - 2, by omega⟩ = true := by
      cases h : dirs ⟨k - i - 2, by omega⟩
      · exfalso; exact hstep2 (h.trans hj1_f.symm)
      · rfl
    refine close_sEqOneFwd_3c_step ih hD hcard hn5 hk
      (containsCopy_orientedPath_revFlipDirs_iff hD dirs)
      (not_grunbaum_and_anti_revFlipDirs hnot) hmax hmin hi1 hv hv_out hR_sizes h3c
      (by rw [revFlipDirs_val dirs (i - 1) (k - i) (by omega) hj0_hi (by omega)]; exact hj0_t)
      (by rw [revFlipDirs_val dirs i (k - i - 1) (by omega) (by omega) (by omega)]; exact hj1_f)
      (by rw [revFlipDirs_val dirs (i + 1) (k - i - 2) (by omega) (by omega) (by omega)]
          exact hj2_t)
      (fun hi_eq ↦ by
        exfalso
        have hj0_f := htail_eval (k - 1) (by omega) (by omega)
        have hodd : (k - 1 - (i + 2)) % 2 = 1 := by
          subst hi_eq; rcases hR_sizes with h | h | h <;> omega
        have hj0_t' : dirs ⟨k - 1, by omega⟩ = true := by
          have : k - 1 = k - i := by omega
          simpa [this] using hj0_t
        rw [hj0_t'] at hj0_f
        have hmod := decide_eq_true_eq.mp hj0_f.symm
        omega)
      (fun hi_eq ↦ by
        have hk8 : 8 ≤ k := by subst hi_eq; rcases hR_sizes with h | h | h <;> omega
        have hdi2_eq : dirs ⟨2, by omega⟩ = false := by subst hi_eq; exact hdi
        refine ⟨k - 3, by omega, by omega, ?_⟩
        rw [revFlipDirs_val dirs (k - 3) 2 (by omega) (by omega) (by omega)]; exact hdi2_eq)
  · have hj0_f : dirs ⟨k - i, hj0_hi⟩ = false := by
      have h := reverseDirs_val dirs (i - 1) (k - i) (by omega) hj0_hi (by omega)
      rw [hrev_val] at h
      cases h0v : dirs ⟨k - i, hj0_hi⟩
      · rfl
      · rw [h0v] at h; cases h
    have hj1_t : dirs ⟨k - i - 1, by omega⟩ = true := by
      cases h : dirs ⟨k - i - 1, by omega⟩
      · exfalso; exact hstep1 (h.trans hj0_f.symm)
      · rfl
    have hj2_f : dirs ⟨k - i - 2, by omega⟩ = false := by
      cases h : dirs ⟨k - i - 2, by omega⟩
      · rfl
      · exfalso; exact hstep2 (h.trans hj1_t.symm)
    refine close_sEqOneFwd_3c_step ih hD hcard hn5 hk
      (containsCopy_orientedPath_reverseDirs_iff D dirs)
      (not_grunbaum_and_anti_reverseDirs hnot) hmax hmin hi1 hv hv_out hR_sizes h3c
      hrev_val
      (by rw [reverseDirs_val dirs i (k - i - 1) (by omega) (by omega) (by omega), hj1_t]; rfl)
      (by rw [reverseDirs_val dirs (i + 1) (k - i - 2) (by omega) (by omega) (by omega), hj2_f]
          rfl)
      (fun hi_eq ↦ by
        have hxi0 : dirs ⟨0, by omega⟩ = true := by subst hi_eq; exact hxi
        rw [reverseDirs_val dirs (k - 1) 0 (by omega) (by omega) (by omega), hxi0]; rfl)
      (fun hi_eq ↦ by
        have hk8 : 8 ≤ k := by subst hi_eq; rcases hR_sizes with h | h | h <;> omega
        have hxi1 : dirs ⟨1, by omega⟩ = true := by subst hi_eq; exact hxi
        refine ⟨k - 2, by omega, by omega, ?_⟩
        rw [reverseDirs_val dirs (k - 2) 1 (by omega) (by omega) (by omega), hxi1]; rfl)

private lemma close_sEqOneFwd_3d_card4 {V : Type u} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 9) (dirs : Fin 8 → Bool)
    (hreg : ∀ w : V, D.inDegree w = 4 ∧ D.outDegree w = 4)
    {v u₁ a : V} (hu₁ : u₁ ∈ D.outNeighborSet v) (ha : a ∈ D.inNeighborSet v)
    (hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
    (hex_R : ∃ _ : Fintype ↑(D.outNeighborSet v \ {u₁}),
      (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException)
    (ha_sink : ∀ x ∈ D.inNeighborSet v \ {a}, D.Adj x a)
    (hex_T1 : ∃ _ : Fintype ↑(D.inNeighborSet v \ {a}),
      (D.induce (D.inNeighborSet v \ {a})).IsGrunbaumException)
    (hd0 : dirs 0 = true) (hd1 : dirs 1 = false) (hd2 : dirs 2 = true) (hd3 : dirs 3 = true)
    (hd4 : dirs 4 = false) (hd5 : dirs 5 = false) (hd6 : dirs 6 = true) (hd7 : dirs 7 = false)
    (hno_reach2' : ∀ (g : (orientedPath 3 (sliceDirs (reverseDirs dirs) 0 3 (by omega))).Copy
        (D.reverse.induce (D.reverse.inNeighborSet v))),
      ∀ w ∈ D.reverse.outNeighborSet v \ {a}, ¬ D.reverse.Adj (g (Fin.last 3)).1 w) :
    (orientedPath 8 dirs).ContainsCopy D := by
  classical
  obtain ⟨instR, hexR⟩ := hex_R
  have hex_R_cl : (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException :=
    grunbaum_transfer_fintype instR _ hexR
  obtain ⟨instT1, hexT1⟩ := hex_T1
  have hex_T1' : (D.induce (D.inNeighborSet v \ {a})).IsGrunbaumException :=
    grunbaum_transfer_fintype instT1 _ hexT1
  have hv_in : D.inDegree v = 4 := (hreg v).1
  have hv_out : D.outDegree v = 4 := (hreg v).2
  have hdirs_eq : dirs = ![true, false, true, true, false, false, true, false] := by
    ext t; fin_cases t <;> simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
  have hT2_cyc : Nonempty ((D.induce (D.outNeighborSet v \ {u₁})).Iso cycTournamentFinThree) :=
    exists_iso_cycThree_of_grunbaum_card3 (by
      rw [card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem hu₁, ← outDegree_eq_ncard, hv_out])
      hex_R_cl
  have hT1_cyc : Nonempty ((D.induce (D.inNeighborSet v \ {a})).Iso cycTournamentFinThree) :=
    exists_iso_cycThree_of_grunbaum_card3 (by
      rw [card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem ha, ← inDegree_eq_ncard, hv_in])
      hex_T1'
  have ha_beats_R : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj a y := fun y hy ↦ by
    obtain ⟨f₁', hf₁'⟩ :=
      exists_copy_pThree_reverse_ending_at_of_tFourPlus hu₁ hu₁_dom hT2_cyc hy
    have hslice3 : sliceDirs (reverseDirs dirs) 0 3 (by omega) = ![true, false, true] := by
      ext t; fin_cases t <;> simp [sliceDirs_apply, reverseDirs_apply, hdirs_eq]
    let g₀ : (orientedPath 3 ![true, false, true]).Copy
        (D.reverse.induce (D.reverse.inNeighborSet v)) :=
      ⟨⟨fun t ↦ ⟨(f₁' t).1, by rw [inNeighborSet_reverse]; exact (f₁' t).2⟩,
          fun hab ↦ by simpa [reverse_adj, induce_adj] using f₁'.map_adj hab⟩,
        fun _ _ h ↦ f₁'.injective (Subtype.ext (congrArg Subtype.val h))⟩
    let g : (orientedPath 3 (sliceDirs (reverseDirs dirs) 0 3 (by omega))).Copy
        (D.reverse.induce (D.reverse.inNeighborSet v)) :=
      orientedPathCast rfl (fun t ↦ (congrFun hslice3 t).symm) g₀
    have hglast : (g (Fin.last 3)).1 = y := by
      dsimp only [g]
      rw [orientedPathCast_last]
      exact congrArg Subtype.val hf₁'
    have hno_in_y : ∀ x ∈ D.inNeighborSet v \ {a}, ¬ D.Adj x y := fun x hx hxy ↦
      hno_reach2' g x (by simpa [outNeighborSet_reverse] using hx)
        (by change D.Adj x (g (Fin.last 3)).1; rwa [hglast])
    have hay_ne : a ≠ y := fun h ↦
      Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) ha (h ▸ hy.1)
    refine (hD.adj_or_adj hay_ne).resolve_right fun hya ↦ ?_
    have hsub : Finset.univ.filter (fun w : V ↦ D.Adj w y) ⊆
        ({v, u₁} : Finset V) ∪
          Finset.univ.filter (fun w : V ↦ w ∈ D.outNeighborSet v \ {u₁} ∧ D.Adj w y) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      by_cases hwv : w = v
      · exact .inl (.inl hwv)
      · by_cases hwu : w = u₁
        · exact .inl (.inr hwu)
        · rcases hD.adj_or_adj hwv with h1 | h2
          · have hwa : w = a := by
              by_contra hwa
              exact hno_in_y w ⟨h1, hwa⟩ hw
            subst hwa; exact (hD.isOriented.not_adj_symm hya hw).elim
          · exact .inr ⟨⟨h2, hwu⟩, hw⟩
    have hNR_eq : (Finset.univ.filter (fun w : V ↦
        w ∈ D.outNeighborSet v \ {u₁} ∧ D.Adj w y)).card =
        (D.induce (D.outNeighborSet v \ {u₁})).inDegree ⟨y, hy⟩ := by
      rw [inDegree_eq_card_filter]
      refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2.1⟩)
        (fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hw ⊢
          exact hw.2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun z hz ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hz
          exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hz⟩, Subtype.eta z z.2⟩)
    have hNR_bal := hex_R_cl.two_mul_inDegree_add_one ⟨y, hy⟩
    have hR3 : Fintype.card ↑(D.outNeighborSet v \ {u₁}) = 3 := by
      rw [card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem hu₁, ← outDegree_eq_ncard, hv_out]
    have hNR_le1 : (Finset.univ.filter (fun w : V ↦
        w ∈ D.outNeighborSet v \ {u₁} ∧ D.Adj w y)).card = 1 := by omega
    have hcard_le := Finset.card_le_card hsub
    have hunion := Finset.card_union_le ({v, u₁} : Finset V)
      (Finset.univ.filter fun w : V ↦ w ∈ D.outNeighborSet v \ {u₁} ∧ D.Adj w y)
    have hin : (Finset.univ.filter fun w : V ↦ D.Adj w y).card = D.inDegree y :=
      (inDegree_eq_card_filter D y).symm
    rw [hin, (hreg y).1] at hcard_le
    have h2 : ({v, u₁} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  exact case_two_s_eq_one_fwd_card4_symm hD hcard dirs hreg hu₁ ha hu₁_dom hT2_cyc
    ha_sink hT1_cyc ha_beats_R hdirs_eq

private lemma close_sEqOneFwd_3d_ge6 {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {k i : ℕ} (_hk : k + 1 = n)
    (hi6 : 6 ≤ i) (hi_even : Even i) (hi_lt_n : i < n)
    (dirs' : Fin k → Bool) (hreg : ∀ w : V, D.inDegree w = i ∧ D.outDegree w = i)
    {v u₁ a : V} (hu₁ : u₁ ∈ D.outNeighborSet v) (ha : a ∈ D.inNeighborSet v)
    (hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
    (hex_R : ∃ _ : Fintype ↑(D.outNeighborSet v \ {u₁}),
      (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException)
    (hi_le' : i - 1 ≤ k)
    (hno_reach2' : ∀ (g : (orientedPath (i - 1) (sliceDirs dirs' 0 (i - 1) hi_le')).Copy
        (D.reverse.induce (D.reverse.inNeighborSet v))),
      ∀ w ∈ D.reverse.outNeighborSet v \ {a}, ¬ D.reverse.Adj (g (Fin.last (i - 1))).1 w) :
    False := by
  classical
  obtain ⟨instR, hexR⟩ := hex_R
  have hex_R_cl : (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException :=
    grunbaum_transfer_fintype instR _ hexR
  have hv_in : D.inDegree v = i := (hreg v).1
  have hv_out : D.outDegree v = i := (hreg v).2
  have hS2_card : Fintype.card ↑(D.reverse.inNeighborSet v) = i := by
    rw [card_inNeighborSet_eq', inDegree_reverse, hv_out]
  have hnot_ex : ¬ ((D.reverse.induce (D.reverse.inNeighborSet v)).IsGrunbaumException ∧
      (orientedPath (i - 1) (sliceDirs dirs' 0 (i - 1) hi_le')).IsAntiDirected) :=
    fun h ↦ not_isGrunbaumException_of_even_card (hS2_card ▸ hi_even) h.1
  obtain ⟨g⟩ := (rosenfeldIH_iff n).mp ih (D.reverse.induce (D.reverse.inNeighborSet v))
    (by omega) ((isTournament_reverse_iff.mpr hD).induce _) (i - 1)
    (sliceDirs dirs' 0 (i - 1) hi_le') (by omega) hnot_ex
  set y : V := (g (Fin.last (i - 1))).1
  have hy_S2 : y ∈ D.outNeighborSet v := by
    rw [← inNeighborSet_reverse]; exact (g (Fin.last (i - 1))).2
  by_cases hyu : y = u₁
  · have hsub_out : (D.inNeighborSet v \ {a}) ∪ (D.outNeighborSet v \ {u₁}) ⊆
        D.outNeighborSet u₁ := by
      intro x hx
      rcases hx with ⟨hx1, hxa⟩ | hx2
      · have hne : u₁ ≠ x := fun h ↦
          Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) hx1 (h ▸ hu₁)
        refine (hD.adj_or_adj hne).resolve_right fun hxu ↦ ?_
        exact hno_reach2' g x (by simpa [outNeighborSet_reverse] using ⟨hx1, hxa⟩)
          (by change D.Adj x y; rwa [hyu])
      · exact hu₁_dom x hx2
    have hdisj12 : Disjoint (D.inNeighborSet v \ {a}) (D.outNeighborSet v \ {u₁}) :=
      (inNeighborSet_disjoint_outNeighborSet hD v).mono Set.sdiff_subset Set.sdiff_subset
    have hnc1 : (D.inNeighborSet v \ {a}).ncard = i - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem ha, ← inDegree_eq_ncard, hv_in]
    have hnc2 : (D.outNeighborSet v \ {u₁}).ncard = i - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hu₁, ← outDegree_eq_ncard, hv_out]
    have hle_nc := Set.ncard_le_ncard hsub_out (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _),
      hnc1, hnc2, ← outDegree_eq_ncard, (hreg u₁).2] at hle_nc
    omega
  · obtain ⟨x, hx, hxy⟩ := exists_inNeighbor_in_T1_diff_sink_of_card_ge6 hD hi6 hu₁
      hv_out hex_R_cl a ⟨hy_S2, hyu⟩ (by rw [(hreg y).1])
    exact hno_reach2' g x (by simpa [outNeighborSet_reverse] using hx) hxy

private lemma close_sEqOneFwd_3d {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (hv_out : D.outDegree v = k - i) (hi_eq_out : i = k - i)
    (hi_sizes : i = 4 ∨ i = 6 ∨ i = 8)
    (hfwd : i = 1 ∨ ∃ h : i - 2 < k, dirs ⟨i - 2, h⟩ = true)
    (hxi : dirs ⟨i - 1, by omega⟩ = true) (hdi : dirs ⟨i, by omega⟩ = false)
    (hdi1 : dirs ⟨i + 1, by omega⟩ = false) (hdi2 : dirs ⟨i + 2, by omega⟩ = true)
    (htail_eval : ∀ (j : ℕ), i + 2 ≤ j → ∀ (hjk : j < k),
      dirs ⟨j, hjk⟩ = decide ((j - (i + 2)) % 2 = 0))
    (u₁ : V) (hu₁ : u₁ ∈ D.outNeighborSet v)
    (hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
    (hex_R : ∃ _ : Fintype ↑(D.outNeighborSet v \ {u₁}),
      (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have : Nonempty V := ⟨v⟩
  have hi4 : 4 ≤ i := by rcases hi_sizes with rfl | rfl | rfl <;> omega
  have hreg : ∀ w : V, D.inDegree w = i ∧ D.outDegree w = i :=
    regular_of_eq_side hD (by omega) hmax hmin hv hi_eq_out
  have hmax_in : D.maxInDegree = i :=
    (maxInDegree_le_iff.mpr fun w ↦ (hreg w).1.le).antisymm (hv ▸ D.inDegree_le_maxInDegree v)
  have hmax_rev : D.reverse.maxInDegree ≤ D.reverse.maxOutDegree := by
    rw [maxInDegree_reverse, maxOutDegree_reverse]
    have := hD.minInDegree_add_maxOutDegree (V := V)
    omega
  have hmin_rev : D.reverse.minInDegree = i := by
    rw [minInDegree_reverse]
    have := hD.minOutDegree_add_maxInDegree (V := V)
    omega
  have hv_rev : D.reverse.inDegree v = i := by rw [inDegree_reverse, hv_out, ← hi_eq_out]
  let dirs' := reverseDirs dirs
  have hd_im2 : dirs ⟨i - 2, by omega⟩ = true := by
    rcases hfwd with rfl | ⟨_, ht⟩
    · omega
    · exact ht
  have him1' : dirs' ⟨i - 1, by omega⟩ = true := by
    change reverseDirs dirs ⟨i - 1, by omega⟩ = true
    rw [reverseDirs_val dirs (i - 1) i (by omega) (by omega) (by omega), hdi]; rfl
  have hi' : dirs' ⟨i, by omega⟩ = false := by
    change reverseDirs dirs ⟨i, by omega⟩ = false
    rw [reverseDirs_val dirs i (i - 1) (by omega) (by omega) (by omega), hxi]; rfl
  have hip1' : dirs' ⟨i + 1, by omega⟩ = false := by
    change reverseDirs dirs ⟨i + 1, by omega⟩ = false
    rw [reverseDirs_val dirs (i + 1) (i - 2) (by omega) (by omega) (by omega), hd_im2]; rfl
  have hb2'_ge2 : 2 ≤ firstBlockLen (flipDirs dirs') i :=
    two_le_firstBlockLen_of_true_true (by omega) (by omega)
      (by rw [flipDirs_apply]; exact congrArg Bool.not hi')
      (by rw [flipDirs_apply]; exact congrArg Bool.not hip1')
  rcases solve_oriented_or_residual ih (isTournament_reverse_iff.mpr hD) hcard hn5 hk dirs'
      (not_grunbaum_and_anti_reverseDirs (not_grunbaum_and_anti_reverse hnot))
      hmax_rev hmin_rev hi1 hv_rev (by omega) him1' with
    hc | hno | ht4 | hsf
  · rw [← hD.containsCopy_orientedPath_reverse_iff dirs,
      ← containsCopy_orientedPath_reverseDirs_iff D.reverse dirs]
    exact hc
  · exfalso; rcases hno.hcases with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
  · exfalso; have := ht4.hb2; omega
  · obtain ⟨a, ha_rev, ha_dom, ⟨instT1, hex_T1⟩, hi_le', hno_reach2'⟩ := hsf.hdata
    have ha : a ∈ D.inNeighborSet v := by simpa [outNeighborSet_reverse] using ha_rev
    have ha_sink : ∀ x ∈ D.inNeighborSet v \ {a}, D.Adj x a := fun x hx ↦
      ha_dom x (by simpa [outNeighborSet_reverse] using hx)
    have hex_T1' : (D.induce (D.inNeighborSet v \ {a})).IsGrunbaumException := by
      rw [← isGrunbaumException_reverse_iff, reverse_induce]
      exact grunbaum_transfer_fintype instT1 _ (by simpa [outNeighborSet_reverse] using hex_T1)
    rcases hi_sizes with rfl | rfl | rfl
    · have hk8 : k = 8 := by omega
      subst hk8
      have hd7 : dirs 7 = false := by
        change dirs ⟨7, by omega⟩ = false
        rw [htail_eval 7 (by omega) (by omega)]; decide
      have hd1 : dirs 1 = false := by
        have h := reverseDirs_val dirs 6 1 (by omega) (by omega) (by omega)
        change dirs' ⟨6, by omega⟩ = !dirs 1 at h
        have h6' : dirs' ⟨6, by omega⟩ = true := hsf.hdi2
        rw [h6'] at h; revert h; cases dirs 1 <;> simp
      have hd0 : dirs 0 = true := by
        have h7' := antidirected_slice_eval hsf.hi2_lt hsf.hdi2 hsf.had_tail 7 (by omega) (by omega)
        have h7'_f : dirs' ⟨7, by omega⟩ = false := by simpa using h7'
        have h := reverseDirs_val dirs 7 0 (by omega) (by omega) (by omega)
        change dirs' ⟨7, by omega⟩ = !dirs 0 at h
        rw [h7'_f] at h; revert h; cases dirs 0 <;> simp
      exact close_sEqOneFwd_3d_card4 hD (by omega) dirs hreg hu₁ ha hu₁_dom hex_R ha_sink
        ⟨inferInstance, hex_T1'⟩ hd0 hd1 hd_im2 hxi hdi hdi1 hdi2 hd7 hno_reach2'
    · exact (close_sEqOneFwd_3d_ge6 ih hD hk (by omega) ⟨3, rfl⟩ (by omega) dirs' hreg hu₁ ha
        hu₁_dom hex_R hi_le' hno_reach2').elim
    · exact (close_sEqOneFwd_3d_ge6 ih hD hk (by omega) ⟨4, rfl⟩ (by omega) dirs' hreg hu₁ ha
        hu₁_dom hex_R hi_le' hno_reach2').elim

private lemma close_sEqOneFwd_residual {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) {dirs : Fin k → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) (hi_lt : i - 1 < k) (hxi : dirs ⟨i - 1, hi_lt⟩ = true)
    (r : SEqOneFwdRes D dirs i v) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  obtain ⟨u₁, hu₁, hu₁_dom, hex_R, _, _⟩ := r.hdata
  obtain ⟨instR, hex_R'⟩ := hex_R
  have hex_R_cl : (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException :=
    grunbaum_transfer_fintype instR _ hex_R'
  have hv_out : D.outDegree v = k - i := by have := hD.outDegree_add_inDegree v; omega
  have hR_card : Fintype.card ↑(D.outNeighborSet v \ {u₁}) = k - i - 1 := by
    rw [card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem hu₁, ← outDegree_eq_ncard, hv_out]
  have hR_sizes : k - i = 4 ∨ k - i = 6 ∨ k - i = 8 := by
    rcases hex_R_cl.card_eq with h | h | h <;> omega
  have hi_le_out : i ≤ k - i := by
    have := inDegree_le_outDegree_of_min hD hmax (hv.trans hmin.symm); omega
  have hdi : dirs ⟨i, by omega⟩ = false := by
    have hsp := (firstBlockLen_spec dirs (i - 1)).2 (by rw [r.hb1]; omega)
    simpa [r.hb1, Nat.sub_add_cancel hi1] using hsp
  have hdi1 : dirs ⟨i + 1, by omega⟩ = false := by
    have hsp := firstBlockLen_true_of_mem (flipDirs dirs) (i := i) (j := i + 1) (by omega)
      (by rw [r.hb2]; omega) (by omega)
    simpa [flipDirs_apply] using hsp
  have htail_eval : ∀ (j : ℕ), i + 2 ≤ j → ∀ (hjk : j < k),
      dirs ⟨j, hjk⟩ = decide ((j - (i + 2)) % 2 = 0) :=
    antidirected_slice_eval r.hi2_lt r.hdi2 r.had_tail
  have htail1_eval : ∀ (j : ℕ), i + 1 ≤ j → ∀ (hjk : j < k),
      dirs ⟨j, hjk⟩ = decide ((j - (i + 1)) % 2 = 1) := by
    intro j hja hjk
    rcases eq_or_lt_of_le hja with rfl | hj2
    · simp [hdi1]
    · rw [htail_eval j hj2 hjk]
      by_cases hmod : (j - (i + 2)) % 2 = 0
      · have h1 : (j - (i + 1)) % 2 = 1 := by omega
        simp [hmod, h1]
      · have h0 : (j - (i + 1)) % 2 = 0 := by omega
        simp [hmod, h0]
  rcases lt_or_eq_of_le hi_le_out with hi_lt_out | hi_eq_out
  · by_cases h3a : i = k - i - 1
    · exact close_sEqOneFwd_3a ih hD hcard hn5 hk hnot hmax hmin hi1 hv h3a hdi hdi1
    · by_cases h3b : i = k - i - 2
      · have hi2 : 2 ≤ i := by rcases hR_sizes with h | h | h <;> omega
        have hdi3 : dirs ⟨i + 3, by omega⟩ = false := by
          rw [htail_eval (i + 3) (by omega) (by omega), show i + 3 - (i + 2) = 1 from by omega]
          rfl
        exact close_sEqOneFwd_3b ih hD hcard hn5 hk hnot hmax hmin hi1 hv hi2 h3b hxi hdi hdi1
          r.hdi2 hdi3
      · have h3c : i ≤ k - i - 3 := by omega
        exact close_sEqOneFwd_3c ih hD hcard hn5 hk hnot hmax hmin hi1 hv hv_out hR_sizes h3c hxi
          hdi htail_eval htail1_eval
  · have hi_sizes : i = 4 ∨ i = 6 ∨ i = 8 := by omega
    exact close_sEqOneFwd_3d ih hD hcard hn5 hk hnot hmax hmin hi1 hv hv_out hi_eq_out hi_sizes
      r.hfwd hxi hdi hdi1 r.hdi2 htail_eval u₁ hu₁ hu₁_dom ⟨instR, hex_R'⟩

private lemma solve_oriented_ge_one {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    {v : V} (hv : D.inDegree v = i) :
    (orientedPath k dirs).ContainsCopy D := by
  have hi_le_out := inDegree_le_outDegree_of_min hD hmax (hv.trans hmin.symm)
  have hsum := hD.outDegree_add_inDegree v
  have hi_lt : i - 1 < k := by omega
  have dispatch : ∀ (d : Fin k → Bool),
      ¬ (D.IsGrunbaumException ∧ (orientedPath k d).IsAntiDirected) →
      d ⟨i - 1, hi_lt⟩ = true →
      (orientedPath k d).ContainsCopy D := fun d hd_not hd_xi ↦ by
    rcases solve_oriented_or_residual ih hD hcard hn5 hk d hd_not hmax hmin hi1 hv hi_lt hd_xi with
      hc | hno | ht4 | hsf
    · exact hc
    · exact close_noOut_residual ih hD hcard hn5 hk hd_not hmax hmin hi1 hv hno
    · exact close_tFourPlus_residual ih hD hcard hn5 hk hd_not hmax hmin hi1 hv hi_lt hd_xi ht4
    · exact close_sEqOneFwd_residual ih hD hcard hn5 hk hd_not hmax hmin hi1 hv hi_lt hd_xi hsf
  cases hxi : dirs ⟨i - 1, hi_lt⟩
  · rw [← containsCopy_orientedPath_flipDirs_same_iff hD dirs]
    exact dispatch (flipDirs dirs) (not_grunbaum_and_anti_flipDirs hnot) (by simp [hxi])
  · exact dispatch dirs hnot hxi

end CloseResiduals

/-! ### Section 3: Inductive Step and Main Theorem (`Theorem 4`) -/

section MainTheorem

private lemma rosenfeldIH_step {n : ℕ} (ih : RosenfeldIH.{u} n) : RosenfeldIH.{u} (n + 1) := by
  rw [rosenfeldIH_iff]
  intro W _ E hlt hE k dirs hk hnot
  by_cases hlt_n : Fintype.card W < n
  · exact (rosenfeldIH_iff n).mp ih E hlt_n hE k dirs hk hnot
  · have hcard : Fintype.card W = n := by omega
    by_cases hle4 : Fintype.card W ≤ 4
    · refine containsCopy_orientedPath_of_card_le_four hE hle4 hk dirs ?_
      rintro ⟨hc3, hcyc, had⟩
      exact hnot ⟨isGrunbaumException_iff.mpr (.inl ⟨hc3, hcyc⟩), had⟩
    · have hn5 : 5 ≤ n := by omega
      have hk' : k + 1 = n := by omega
      have hsolve_max : ∀ (T : Digraph W), T.IsTournament →
          T.maxInDegree ≤ T.maxOutDegree →
          ¬ (T.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected) →
          (orientedPath k dirs).ContainsCopy T := fun T hT hmax hnotT ↦ by
        have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v, hv⟩ := T.exists_inDegree_eq_minInDegree
        set i := T.minInDegree
        by_cases hi0 : i = 0
        · have hv0 : T.inDegree v = 0 := hv.trans hi0
          by_cases hdir : IsDirectedDirs k dirs
          · rcases isDirectedDirs_iff_eq_directedDirs.mp hdir with rfl | rfl
            · exact redei_hamiltonian_directedPath hT hk true
            · exact redei_hamiltonian_directedPath hT hk false
          · obtain ⟨f, _⟩ := simple_lemma_part_one ih hT (by omega) (by omega) hv0 hk hdir
              (fun ⟨hk3, _⟩ ↦ by omega)
            exact ⟨f⟩
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          exact solve_oriented_ge_one ih hT hcard hn5 hk' dirs hnotT hmax rfl hi1 hv
      by_cases hmax : E.maxInDegree ≤ E.maxOutDegree
      · exact hsolve_max E hE hmax hnot
      · have hmax_rev : E.reverse.maxInDegree ≤ E.reverse.maxOutDegree := by
          rw [maxInDegree_reverse, maxOutDegree_reverse]; omega
        rw [← hE.containsCopy_orientedPath_reverse_iff dirs]
        exact hsolve_max E.reverse (isTournament_reverse_iff.mpr hE) hmax_rev
          (not_grunbaum_and_anti_reverse hnot)

private lemma forall_rosenfeldIH : ∀ n : ℕ, RosenfeldIH.{u} n
  | 0 => (rosenfeldIH_iff 0).mpr fun _ _ _ hlt _ _ _ _ _ ↦ by omega
  | n + 1 => rosenfeldIH_step (forall_rosenfeldIH n)

/-- **Theorem 4 (`orientedPath` form, Rosenfeld's Conjecture / Havet–Thomassé)**: every finite
tournament `D` (`k + 1 = |V|`) contains a spanning copy of `orientedPath k dirs` if and only if
it is not simultaneously a Grünbaum exception (`T₃`, `T₅`, `T₇`) with `orientedPath k dirs`
anti-directed. -/
theorem theorem_four_orientedPath {V : Type u} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} (hk : k + 1 = Fintype.card V) (dirs : Fin k → Bool) :
    (orientedPath k dirs).ContainsCopy D ↔
      ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected) := by
  refine ⟨fun hc ⟨hex, had⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · exact hex.not_containsCopy_orientedPath_of_isAntiDirected had hk hc
  · exact (rosenfeldIH_iff (Fintype.card V + 1)).mp (forall_rosenfeldIH (Fintype.card V + 1))
      D (Nat.lt_succ_self _) hD k dirs hk hnot

/-- **Theorem 4 (Rosenfeld's Conjecture / Havet–Thomassé)**: every finite tournament `D` contains
a spanning copy of every oriented path `P` of the same order (`|U| = |V|`) if and only if it is
not the case that `D` is one of Grünbaum's three exceptions (`T₃`, `T₅`, `T₇`) and `P` is
anti-directed. -/
theorem theorem_four {U V : Type*} [Fintype U] [Fintype V]
    {P : Digraph U} (hP : P.IsOrientedPath) {D : Digraph V} (hD : D.IsTournament)
    (hcard : Fintype.card U = Fintype.card V) :
    P.ContainsCopy D ↔ ¬ (D.IsGrunbaumException ∧ P.IsAntiDirected) := by
  refine ⟨fun hc ⟨hex, had⟩ ↦ (theorem_two hP had hD hcard).mp hc hex, fun hnot ↦ ?_⟩
  by_cases h0 : Fintype.card U = 0
  · have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
    exact ⟨⟨⟨isEmptyElim, fun {u} _ ↦ isEmptyElim u⟩, fun u ↦ isEmptyElim u⟩⟩
  · obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (Nat.pos_of_ne_zero h0)
    have had_iff : (orientedPath (Fintype.card U - 1) dirs).IsAntiDirected ↔ P.IsAntiDirected := by
      refine ⟨fun had u v w ⟨huv, hvw⟩ ↦
        had (φ u) (φ v) (φ w) ⟨φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvw⟩,
        fun had a b c ⟨hab, hbc⟩ ↦ ?_⟩
      obtain ⟨u, rfl⟩ := φ.surjective a
      obtain ⟨v, rfl⟩ := φ.surjective b
      obtain ⟨w, rfl⟩ := φ.surjective c
      exact had u v w ⟨φ.map_rel_iff.mp hab, φ.map_rel_iff.mp hbc⟩
    rw [φ.containsCopy_iff_left, theorem_four_orientedPath hD (by omega) dirs, had_iff]
    exact hnot

end MainTheorem

end Papers.arxiv_2011_14394
