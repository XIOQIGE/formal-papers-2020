module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.PathOps

/-!
# Small-Order Tournament Classifications and Base Cases ($n \le 4$)

Structural classification of `3`- and `4`-vertex tournaments up to isomorphism and verification of
the `n ≤ 4` base cases of Rosenfeld's conjecture (with Grünbaum's cyclic-triangle exception at
`n = 3`), supporting the formalization of Charbel Bou Hanna, "Paths in tournaments, a simple proof
of Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.fourTournamentOneOneTwoTwo`,
  `Papers.arxiv_2011_14394.fourTournamentOneOneTwoTwo_adj`,
  `Papers.arxiv_2011_14394.isTournament_fourTournamentOneOneTwoTwo`
- `Papers.arxiv_2011_14394.containsCopy_orientedPath_tFourPlus`,
  `Papers.arxiv_2011_14394.containsCopy_orientedPath_tFourPlus_reverse`,
  `Papers.arxiv_2011_14394.containsCopy_orientedPath_fourTournamentOneOneTwoTwo`
- `Papers.arxiv_2011_14394.isTrans_or_iso_cycTournamentFinThree`,
  `Papers.arxiv_2011_14394.eq_isTFourPlus_or_reverse_or_isTrans_or_iso_oneOneTwoTwo`
- `Papers.arxiv_2011_14394.containsCopy_orientedPath_cycTournamentFinThree`,
  `Papers.arxiv_2011_14394.containsCopy_orientedPath_of_card_eq_four`,
  `Papers.arxiv_2011_14394.containsCopy_orientedPath_of_card_le_four`,
  `Papers.arxiv_2011_14394.containsCopy_isOrientedPath_of_card_le_four`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, base cases $n \le 4$ in the proof of the main
  result): classification of $3$- and $4$-tournaments (`fourTournamentOneOneTwoTwo`,
  `isTrans_or_iso_cycTournamentFinThree`,
  `eq_isTFourPlus_or_reverse_or_isTrans_or_iso_oneOneTwoTwo`), explicit Hamiltonian
  oriented-path embeddings (`containsCopy_orientedPath_tFourPlus`,
  `containsCopy_orientedPath_tFourPlus_reverse`,
  `containsCopy_orientedPath_fourTournamentOneOneTwoTwo`,
  `containsCopy_orientedPath_cycTournamentFinThree`), and the $n \le 4$ oriented-path
  containment theorem (`containsCopy_orientedPath_of_card_le_four`,
  `containsCopy_isOrientedPath_of_card_le_four`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

/-! ### Section 1: The Strong `4`-Tournament `fourTournamentOneOneTwoTwo` -/

section FourTournamentOneOneTwoTwo

/-- The canonical strong `4`-vertex tournament on `Fin 4` with score multiset `(1, 1, 2, 2)`,
having arcs `0 → {1, 2}`, `1 → 2`, `2 → 3`, and `3 → {0, 1}`. -/
def fourTournamentOneOneTwoTwo : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1))

lemma fourTournamentOneOneTwoTwo_def :
    fourTournamentOneOneTwoTwo =
      ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ (v = 0 ∨ v = 1))⟩ := by rfl

@[simp, grind =] theorem fourTournamentOneOneTwoTwo_adj (u v : Fin 4) :
    fourTournamentOneOneTwoTwo.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ (v = 0 ∨ v = 1)) := by rfl

/-- Decidable adjacency instance for `fourTournamentOneOneTwoTwo`. -/
instance instDecidableRelFourTournamentOneOneTwoTwoAdj :
    DecidableRel fourTournamentOneOneTwoTwo.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1))))

/-- `fourTournamentOneOneTwoTwo` is a tournament on `Fin 4`. -/
theorem isTournament_fourTournamentOneOneTwoTwo : fourTournamentOneOneTwoTwo.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

end FourTournamentOneOneTwoTwo

/-! ### Section 2: Explicit Hamiltonian Oriented-Path Embeddings on `Fin 4` -/

section FourVertexPathEmbeddings

private lemma fin_three_bool_eta (dirs : Fin 3 → Bool) :
    dirs = ![dirs 0, dirs 1, dirs 2] := by
  ext i; fin_cases i <;> rfl

private lemma containsCopy_orientedPath_of_witness {k : ℕ} {D : Digraph (Fin (k + 1))}
    (dirs : Fin k → Bool) (f : Fin (k + 1) → Fin (k + 1)) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k,
      if dirs i then D.Adj (f i.castSucc) (f i.succ) else D.Adj (f i.succ) (f i.castSucc)) :
    (orientedPath k dirs).ContainsCopy D :=
  ⟨Copy.ofOrientedPathFun f hinj hadj⟩

/-- `tFourPlus` contains a Hamiltonian copy of `orientedPath 3 dirs` for every direction tuple
`dirs : Fin 3 → Bool`. -/
theorem containsCopy_orientedPath_tFourPlus (dirs : Fin 3 → Bool) :
    (orientedPath 3 dirs).ContainsCopy tFourPlus := by
  rw [fin_three_bool_eta dirs]
  cases dirs 0 <;> cases dirs 1 <;> cases dirs 2
  · exact containsCopy_orientedPath_of_witness _ ![3, 2, 1, 0] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![2, 1, 0, 3] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![1, 0, 3, 2] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![1, 0, 2, 3] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![0, 3, 2, 1] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![1, 2, 0, 3] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![1, 2, 3, 0] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![0, 1, 2, 3] (by decide)
      (fun i ↦ by fin_cases i <;> simp)

/-- `tFourPlus.reverse` contains a Hamiltonian copy of `orientedPath 3 dirs` for every direction
tuple `dirs : Fin 3 → Bool`. -/
theorem containsCopy_orientedPath_tFourPlus_reverse (dirs : Fin 3 → Bool) :
    (orientedPath 3 dirs).ContainsCopy tFourPlus.reverse := by
  rw [← flipDirs_flipDirs dirs, containsCopy_orientedPath_flipDirs_iff]
  exact containsCopy_orientedPath_tFourPlus (flipDirs dirs)

/-- `fourTournamentOneOneTwoTwo` contains a Hamiltonian copy of `orientedPath 3 dirs` for every
direction tuple `dirs : Fin 3 → Bool`. -/
theorem containsCopy_orientedPath_fourTournamentOneOneTwoTwo (dirs : Fin 3 → Bool) :
    (orientedPath 3 dirs).ContainsCopy fourTournamentOneOneTwoTwo := by
  rw [fin_three_bool_eta dirs]
  cases dirs 0 <;> cases dirs 1 <;> cases dirs 2
  · exact containsCopy_orientedPath_of_witness _ ![3, 2, 1, 0] (by decide) (by decide)
  · exact containsCopy_orientedPath_of_witness _ ![2, 1, 3, 0] (by decide) (by decide)
  · exact containsCopy_orientedPath_of_witness _ ![2, 0, 1, 3] (by decide) (by decide)
  · exact containsCopy_orientedPath_of_witness _ ![1, 0, 2, 3] (by decide) (by decide)
  · exact containsCopy_orientedPath_of_witness _ ![0, 2, 1, 3] (by decide) (by decide)
  · exact containsCopy_orientedPath_of_witness _ ![3, 1, 0, 2] (by decide) (by decide)
  · exact containsCopy_orientedPath_of_witness _ ![2, 3, 1, 0] (by decide) (by decide)
  · exact containsCopy_orientedPath_of_witness _ ![0, 1, 2, 3] (by decide) (by decide)

end FourVertexPathEmbeddings

/-! ### Section 3: Classifications of `3`-Tournaments and `4`-Tournaments -/

section Classifications

/-- Every `3`-vertex tournament is either transitive or isomorphic to `cycTournamentFinThree`. -/
theorem isTrans_or_iso_cycTournamentFinThree {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 3) :
    IsTrans V D.Adj ∨ Nonempty (D.Iso cycTournamentFinThree) := by
  by_cases htrans : IsTrans V D.Adj
  · exact .inl htrans
  · refine .inr ?_
    have hnot : ∃ a b c : V, D.Adj a b ∧ D.Adj b c ∧ ¬ D.Adj a c := by
      by_contra hall; push Not at hall; exact htrans ⟨hall⟩
    obtain ⟨a, b, c, hab, hbc, hnac⟩ := hnot
    have hab_ne : a ≠ b := hD.isLoopless.ne_of_adj hab
    have hbc_ne : b ≠ c := hD.isLoopless.ne_of_adj hbc
    have hac_ne : a ≠ c := fun h ↦ hD.isOriented hab (h ▸ hbc)
    have hca : D.Adj c a := (hD.adj_or_adj hac_ne).resolve_left hnac
    let g : Fin 3 → V := ![a, b, c]
    have hginj : Function.Injective g := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [g, hab_ne.symm, hbc_ne.symm, hac_ne.symm]
    let e : Fin 3 ≃ V := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hginj, (Fintype.card_fin 3).trans hcard.symm⟩)
    let φ : cycTournamentFinThree.Iso D :=
      { toEquiv := e
        map_rel_iff' := fun {i j} ↦ by
          change D.Adj (g i) (g j) ↔ cycTournamentFinThree.Adj i j
          fin_cases i <;> fin_cases j <;>
            simp [g, hab, hbc, hca, hD.isLoopless.not_adj_self,
              hD.isOriented.not_adj_symm hab, hD.isOriented.not_adj_symm hbc,
              hD.isOriented.not_adj_symm hca] }
    exact ⟨φ.symm⟩

private lemma isTFourPlus_or_isTrans_of_inDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 4) {v : V} (hv : D.inDegree v = 0) :
    IsTFourPlus D ∨ IsTrans V D.Adj := by
  classical
  have hcard' : Fintype.card ({v}ᶜ : Set V) = 3 := by
    have heq : ({v}ᶜ : Set V) ≃ Finset.univ.erase v :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    rw [Fintype.card_congr heq, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  rcases isTrans_or_iso_cycTournamentFinThree (hD.induce ({v}ᶜ : Set V)) hcard' with htr | hcyc
  · refine .inr ⟨fun a b c hab hbc ↦ ?_⟩
    have hbv : b ≠ v := fun h ↦ inDegree_eq_zero_iff.mp hv a (h ▸ hab)
    have hcv : c ≠ v := fun h ↦ inDegree_eq_zero_iff.mp hv b (h ▸ hbc)
    by_cases hav : a = v
    · exact hav ▸ hD.inDegree_eq_zero_iff_forall_ne_adj.mp hv c hcv
    · exact induce_adj.mp
        (htr.trans (⟨a, hav⟩ : ({v}ᶜ : Set V)) ⟨b, hbv⟩ ⟨c, hcv⟩
          (induce_adj.mpr hab) (induce_adj.mpr hbc))
  · exact .inl ((isTFourPlus_iff_exists_source_induce_cyc hcard hD).mpr ⟨v, hv, hcyc⟩)

private lemma outDegree_eq_sum_four {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (e : Fin 4 ≃ V) (x : V) :
    D.outDegree x =
      (if D.Adj x (e 0) then 1 else 0) + (if D.Adj x (e 1) then 1 else 0) +
        (if D.Adj x (e 2) then 1 else 0) + (if D.Adj x (e 3) then 1 else 0) := by
  rw [outDegree_eq_card_filter, Finset.card_filter, ← e.sum_comp, Fin.sum_univ_four]

private lemma iso_fourTournamentOneOneTwoTwo_of_equiv {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (e : Fin 4 ≃ V)
    (hd0 : D.outDegree (e 0) = 2) (hd1 : D.outDegree (e 1) = 1)
    (hd2 : D.outDegree (e 2) = 1) (hd3 : D.outDegree (e 3) = 2) :
    Nonempty (D.Iso fourTournamentOneOneTwoTwo) := by
  classical
  obtain ⟨e₁, he₁0, he₁1, he₁2, h30⟩ :
      ∃ e₁ : Fin 4 ≃ V, D.outDegree (e₁ 0) = 2 ∧ D.outDegree (e₁ 1) = 1 ∧
        D.outDegree (e₁ 2) = 1 ∧ D.Adj (e₁ 3) (e₁ 0) := by
    rcases hD.adj_or_adj (e.injective.ne (by decide : (3 : Fin 4) ≠ 0)) with h30 | h03
    · exact ⟨e, hd0, hd1, hd2, h30⟩
    · exact ⟨(Equiv.ofBijective (![3, 1, 2, 0] : Fin 4 → Fin 4) (by decide)).trans e,
        hd3, hd1, hd2, h03⟩
  obtain ⟨e₂, he₂0, he₂1, he₂2, h30', h12'⟩ :
      ∃ e₂ : Fin 4 ≃ V, D.outDegree (e₂ 0) = 2 ∧ D.outDegree (e₂ 1) = 1 ∧
        D.outDegree (e₂ 2) = 1 ∧ D.Adj (e₂ 3) (e₂ 0) ∧ D.Adj (e₂ 1) (e₂ 2) := by
    rcases hD.adj_or_adj (e₁.injective.ne (by decide : (1 : Fin 4) ≠ 2)) with h12 | h21
    · exact ⟨e₁, he₁0, he₁1, he₁2, h30, h12⟩
    · exact ⟨(Equiv.ofBijective (![0, 2, 1, 3] : Fin 4 → Fin 4) (by decide)).trans e₁,
        he₁0, he₁2, he₁1, h30, h21⟩
  have hs0 := outDegree_eq_sum_four D e₂ (e₂ 0)
  have hn00 : ¬ D.Adj (e₂ 0) (e₂ 0) := hD.isLoopless.not_adj_self _
  have hn03 : ¬ D.Adj (e₂ 0) (e₂ 3) := hD.isOriented.not_adj_symm h30'
  have h01 : D.Adj (e₂ 0) (e₂ 1) := by
    by_contra hn; simp only [he₂0, hn00, hn, hn03, ↓reduceIte] at hs0; split_ifs at hs0 <;> omega
  have h02 : D.Adj (e₂ 0) (e₂ 2) := by
    by_contra hn; simp only [he₂0, hn00, h01, hn, hn03, ↓reduceIte] at hs0; omega
  have hs1 := outDegree_eq_sum_four D e₂ (e₂ 1)
  have hn11 : ¬ D.Adj (e₂ 1) (e₂ 1) := hD.isLoopless.not_adj_self _
  have hn13 : ¬ D.Adj (e₂ 1) (e₂ 3) := fun h13 ↦ by
    simp only [he₂1, hn11, h12', h13, ↓reduceIte] at hs1; split_ifs at hs1 <;> omega
  have h31 : D.Adj (e₂ 3) (e₂ 1) :=
    (hD.adj_or_adj (e₂.injective.ne (by decide : (3 : Fin 4) ≠ 1))).resolve_right hn13
  have hs2 := outDegree_eq_sum_four D e₂ (e₂ 2)
  have hn22 : ¬ D.Adj (e₂ 2) (e₂ 2) := hD.isLoopless.not_adj_self _
  have hn20 : ¬ D.Adj (e₂ 2) (e₂ 0) := hD.isOriented.not_adj_symm h02
  have hn21 : ¬ D.Adj (e₂ 2) (e₂ 1) := hD.isOriented.not_adj_symm h12'
  have h23 : D.Adj (e₂ 2) (e₂ 3) := by
    by_contra hn; simp only [he₂2, hn20, hn21, hn22, hn, ↓reduceIte] at hs2; omega
  let φ : fourTournamentOneOneTwoTwo.Iso D :=
    { toEquiv := e₂
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [h01, h02, h12', h23, h30', h31, hD.isLoopless.not_adj_self,
            hD.isOriented.not_adj_symm h01, hD.isOriented.not_adj_symm h02,
            hD.isOriented.not_adj_symm h12', hD.isOriented.not_adj_symm h23,
            hD.isOriented.not_adj_symm h30', hD.isOriented.not_adj_symm h31] }
  exact ⟨φ.symm⟩

/-- **Classification of `4`-vertex tournaments**: every tournament `D` on `4` vertices satisfies
`IsTFourPlus D`, `IsTFourPlus D.reverse`, `IsTrans V D.Adj`, or is isomorphic to
`fourTournamentOneOneTwoTwo`. -/
theorem eq_isTFourPlus_or_reverse_or_isTrans_or_iso_oneOneTwoTwo {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hcard : Fintype.card V = 4) :
    IsTFourPlus D ∨ IsTFourPlus D.reverse ∨ IsTrans V D.Adj ∨
      Nonempty (D.Iso fourTournamentOneOneTwoTwo) := by
  by_cases hsrc : ∃ v : V, D.inDegree v = 0
  · obtain ⟨v, hv⟩ := hsrc
    rcases isTFourPlus_or_isTrans_of_inDegree_eq_zero hD hcard hv with h1 | h3
    exacts [.inl h1, .inr (.inr (.inl h3))]
  · by_cases hsnk : ∃ v : V, D.outDegree v = 0
    · obtain ⟨v, hv⟩ := hsnk
      have hv' : D.reverse.inDegree v = 0 := by simpa using hv
      rcases isTFourPlus_or_isTrans_of_inDegree_eq_zero
          (isTournament_reverse_iff.mpr hD) hcard hv' with h2 | htr
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inl ⟨fun a b c hab hbc ↦ htr.trans c b a hbc hab⟩))
    · refine .inr (.inr (.inr ?_))
      push Not at hsrc hsnk
      have hdeg : ∀ x : V, D.outDegree x = 1 ∨ D.outDegree x = 2 := fun x ↦ by
        have hadd := hD.outDegree_add_inDegree x
        have hi := hsrc x; have ho := hsnk x; omega
      let e₀ : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
      have hsum : D.outDegree (e₀ 0) + D.outDegree (e₀ 1) +
          D.outDegree (e₀ 2) + D.outDegree (e₀ 3) = 6 := by
        have h := D.sum_outDegree_eq_arcCount
        have hc42 : Nat.choose 4 2 = 6 := by decide
        rw [hD.arcCount_eq_choose_two, hcard, hc42, ← e₀.sum_comp, Fin.sum_univ_four] at h
        exact h
      rcases hdeg (e₀ 0) with h0 | h0 <;> rcases hdeg (e₀ 1) with h1 | h1 <;>
        rcases hdeg (e₀ 2) with h2 | h2 <;> rcases hdeg (e₀ 3) with h3 | h3 <;> try omega
      · exact iso_fourTournamentOneOneTwoTwo_of_equiv hD
          ((Equiv.ofBijective (![2, 1, 0, 3] : Fin 4 → Fin 4) (by decide)).trans e₀) h2 h1 h0 h3
      · exact iso_fourTournamentOneOneTwoTwo_of_equiv hD
          ((Equiv.ofBijective (![1, 0, 2, 3] : Fin 4 → Fin 4) (by decide)).trans e₀) h1 h0 h2 h3
      · exact iso_fourTournamentOneOneTwoTwo_of_equiv hD
          ((Equiv.ofBijective (![1, 0, 3, 2] : Fin 4 → Fin 4) (by decide)).trans e₀) h1 h0 h3 h2
      · exact iso_fourTournamentOneOneTwoTwo_of_equiv hD e₀ h0 h1 h2 h3
      · exact iso_fourTournamentOneOneTwoTwo_of_equiv hD
          ((Equiv.ofBijective (![0, 1, 3, 2] : Fin 4 → Fin 4) (by decide)).trans e₀) h0 h1 h3 h2
      · exact iso_fourTournamentOneOneTwoTwo_of_equiv hD
          ((Equiv.ofBijective (![0, 3, 2, 1] : Fin 4 → Fin 4) (by decide)).trans e₀) h0 h3 h2 h1

end Classifications

/-! ### Section 4: Base Cases (`n ≤ 4`) of Rosenfeld's Conjecture -/

section BaseCases

/-- `cycTournamentFinThree` contains a Hamiltonian copy of every `3`-vertex oriented path that is
not anti-directed. -/
theorem containsCopy_orientedPath_cycTournamentFinThree {dirs : Fin 2 → Bool}
    (hnot : ¬ (orientedPath 2 dirs).IsAntiDirected) :
    (orientedPath 2 dirs).ContainsCopy cycTournamentFinThree := by
  have heq : dirs 0 = dirs 1 := by
    by_contra hne
    exact hnot (isAntiDirected_orientedPath_iff.mpr fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; exact hne)
  have heta : dirs = ![dirs 0, dirs 1] := by ext i; fin_cases i <;> rfl
  rw [heta, ← heq]
  cases dirs 0
  · exact containsCopy_orientedPath_of_witness _ ![2, 1, 0] (by decide)
      (fun i ↦ by fin_cases i <;> simp)
  · exact containsCopy_orientedPath_of_witness _ ![0, 1, 2] (by decide)
      (fun i ↦ by fin_cases i <;> simp)

/-- Every `4`-vertex tournament contains a Hamiltonian copy of `orientedPath 3 dirs` for every
direction tuple `dirs : Fin 3 → Bool`. -/
theorem containsCopy_orientedPath_of_card_eq_four {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 4) (dirs : Fin 3 → Bool) :
    (orientedPath 3 dirs).ContainsCopy D := by
  rcases eq_isTFourPlus_or_reverse_or_isTrans_or_iso_oneOneTwoTwo hD hcard with
    h1 | h2 | htrans | h4
  · obtain ⟨φ⟩ := isTFourPlus_iff.mp h1
    exact φ.containsCopy_iff_right.mpr (containsCopy_orientedPath_tFourPlus dirs)
  · obtain ⟨φ⟩ := isTFourPlus_iff.mp h2
    rw [← reverse_reverse D, ← flipDirs_flipDirs dirs, containsCopy_orientedPath_flipDirs_iff]
    exact φ.containsCopy_iff_right.mpr (containsCopy_orientedPath_tFourPlus (flipDirs dirs))
  · exact orientedPath_containsCopy_of_isTournament_isTrans 3 dirs hD htrans (by omega)
  · obtain ⟨φ⟩ := h4
    exact φ.containsCopy_iff_right.mpr (containsCopy_orientedPath_fourTournamentOneOneTwoTwo dirs)

/-- **Base cases (`|V| ≤ 4`) for `orientedPath`**: every tournament `D` on `1 ≤ |V| ≤ 4` vertices
contains a Hamiltonian copy of `orientedPath k dirs` (`k + 1 = |V|`) unless `|V| = 3`, `D` is
isomorphic to `cycTournamentFinThree`, and `orientedPath k dirs` is anti-directed. -/
theorem containsCopy_orientedPath_of_card_le_four {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hle : Fintype.card V ≤ 4) {k : ℕ} (hk : k + 1 = Fintype.card V)
    (dirs : Fin k → Bool)
    (hnot : ¬ (Fintype.card V = 3 ∧ Nonempty (D.Iso cycTournamentFinThree) ∧
      (orientedPath k dirs).IsAntiDirected)) :
    (orientedPath k dirs).ContainsCopy D := by
  match k with
  | 0 =>
    obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [show dirs = Fin.elim0 from funext fun i ↦ i.elim0]
    exact ⟨orientedPathSingleton D w⟩
  | 1 =>
    let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hk.symm).symm
    have h01_ne : e 0 ≠ e 1 := e.injective.ne (by decide)
    have hinj01 : Function.Injective ![e 0, e 1] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h01_ne.symm]
    have hinj10 : Function.Injective ![e 1, e 0] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hD.adj_or_adj h01_ne with h01 | h10 <;> cases hd : dirs 0
    · exact ⟨Copy.ofOrientedPathFun ![e 1, e 0] hinj10 fun i ↦ by fin_cases i; simp [hd, h01]⟩
    · exact ⟨Copy.ofOrientedPathFun ![e 0, e 1] hinj01 fun i ↦ by fin_cases i; simp [hd, h01]⟩
    · exact ⟨Copy.ofOrientedPathFun ![e 0, e 1] hinj01 fun i ↦ by fin_cases i; simp [hd, h10]⟩
    · exact ⟨Copy.ofOrientedPathFun ![e 1, e 0] hinj10 fun i ↦ by fin_cases i; simp [hd, h10]⟩
  | 2 =>
    rcases isTrans_or_iso_cycTournamentFinThree hD hk.symm with htrans | hcyc
    · exact orientedPath_containsCopy_of_isTournament_isTrans 2 dirs hD htrans (by omega)
    · obtain ⟨φ⟩ := hcyc
      have hnot' : ¬ (orientedPath 2 dirs).IsAntiDirected := fun had ↦ hnot ⟨hk.symm, ⟨φ⟩, had⟩
      exact φ.containsCopy_iff_right.mpr (containsCopy_orientedPath_cycTournamentFinThree hnot')
  | 3 =>
    exact containsCopy_orientedPath_of_card_eq_four hD hk.symm dirs
  | k + 4 => omega

/-- **Base cases (`|V| ≤ 4`) for general `IsOrientedPath`**: every tournament `D` on `|V| ≤ 4`
vertices contains a spanning copy of any oriented path `P` with `|U| = |V|`, unless `|V| = 3`, `D`
is isomorphic to `cycTournamentFinThree`, and `P` is anti-directed. -/
theorem containsCopy_isOrientedPath_of_card_le_four {U V : Type*} [Fintype U] [Fintype V]
    {P : Digraph U} (hP : P.IsOrientedPath) {D : Digraph V} (hD : D.IsTournament)
    (hle : Fintype.card V ≤ 4) (hcard : Fintype.card U = Fintype.card V)
    (hnot : ¬ (Fintype.card V = 3 ∧ Nonempty (D.Iso cycTournamentFinThree) ∧ P.IsAntiDirected)) :
    P.ContainsCopy D := by
  by_cases h0 : Fintype.card U = 0
  · have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
    exact ⟨⟨⟨hempty.elim, by intro u; exact hempty.elim u⟩, by intro u; exact hempty.elim u⟩⟩
  · obtain ⟨dirs, ⟨ψ⟩⟩ := hP.exists_iso_orientedPath (Nat.pos_of_ne_zero h0)
    have hnot' : ¬ (Fintype.card V = 3 ∧ Nonempty (D.Iso cycTournamentFinThree) ∧
        (orientedPath (Fintype.card U - 1) dirs).IsAntiDirected) := fun ⟨hc, hcyc, had⟩ ↦
      hnot ⟨hc, hcyc, fun u v w ⟨huv, hvw⟩ ↦
        had (ψ u) (ψ v) (ψ w) ⟨ψ.map_rel_iff.mpr huv, ψ.map_rel_iff.mpr hvw⟩⟩
    exact ψ.containsCopy_iff_left.mpr
      (containsCopy_orientedPath_of_card_le_four hD hle (by omega) dirs hnot')

end BaseCases

end Papers.arxiv_2011_14394
