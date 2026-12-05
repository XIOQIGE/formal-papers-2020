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
# Case 2 Explicit $T^+_4$ Configurations: Figures 1–3 (`Thesis.tex` L141–248)

Formalizes the three explicit Hamiltonian oriented-path constructions when $T_2 \simeq T^+_4$ in
Case 2 ($s = b_2 = 1$, $b_3 = 2$) of the proof of the main theorem (`Theorem 4`): Figure 1
($|T_1| = 3$, $T_1$ transitive), Figure 2 ($|T_1| = 3$, $T_1$ cyclic), and Figure 3 ($|T_1| = 4$,
$T_1 \simeq \overline{T^+_4}$, prefix $P^+(1, 2)$), from Charbel Bou Hanna, "Paths in tournaments,
a simple proof of Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.case_two_tFourPlus_card3_figures`
- `Papers.arxiv_2011_14394.case_two_tFourPlus_card4_figure3`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, Proof of Theorem 4, Case 2, Figures 1–3):
  - Figures 1 & 2 ($|T_1| = 3$, $T_2 = T^+_4$): `case_two_tFourPlus_card3_figures`;
  - Figure 3 ($|T_1| = 4$, $T_2 = T^+_4$, $T_1 = \overline{T_2}$, $x_1 \dots x_4 \equiv P^+(1, 2)$):
    `case_two_tFourPlus_card4_figure3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

section Helpers

private lemma inNeighborSet_disjoint_outNeighborSet' {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (v : V) : Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hD.isOriented.not_adj_symm hx hy

private lemma extract_tFourPlus_decomp {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} (hT4 : IsTFourPlus (D.induce S))
    {s₀ : V} (hs₀ : s₀ ∈ S) (hs₀_src : ∀ y ∈ S \ {s₀}, D.Adj s₀ y) :
    ∃ c₀ c₁ c₂ : V,
      c₀ ∈ S \ {s₀} ∧ c₁ ∈ S \ {s₀} ∧ c₂ ∈ S \ {s₀} ∧
      c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₂ ≠ c₀ ∧
      D.Adj s₀ c₀ ∧ D.Adj s₀ c₁ ∧ D.Adj s₀ c₂ ∧
      D.Adj c₀ c₁ ∧ D.Adj c₁ c₂ ∧ D.Adj c₂ c₀ := by
  obtain ⟨φ⟩ := isTFourPlus_iff.mp hT4
  have hφ0 : φ ⟨s₀, hs₀⟩ = 0 := by
    by_contra hne
    have hadj0 : tFourPlus.Adj 0 (φ ⟨s₀, hs₀⟩) := by rw [tFourPlus_adj]; exact Or.inl ⟨rfl, hne⟩
    have hadjD : D.Adj (φ.symm 0).1 s₀ := by
      have h := φ.symm.map_rel_iff.mpr hadj0
      simpa [induce_adj] using h
    have hne' : (φ.symm 0).1 ≠ s₀ := fun heq ↦ by
      have hsub : φ.symm 0 = ⟨s₀, hs₀⟩ := Subtype.ext heq
      have h := congrArg φ hsub
      simp only [φ.apply_symm_apply] at h
      exact hne h.symm
    exact hD.isOriented.not_adj_symm (hs₀_src (φ.symm 0).1 ⟨(φ.symm 0).2, hne'⟩) hadjD
  have hs₀_eq : (φ.symm 0).1 = s₀ := by
    have h := congrArg Subtype.val (φ.symm_apply_apply ⟨s₀, hs₀⟩)
    simpa [hφ0] using h
  let c₀ := (φ.symm 1).1
  let c₁ := (φ.symm 2).1
  let c₂ := (φ.symm 3).1
  have hval_ne : ∀ {a b : Fin 4}, a ≠ b → (φ.symm a).1 ≠ (φ.symm b).1 := fun hab h ↦
    hab (φ.symm.injective (Subtype.ext h))
  have hadj : ∀ {a b : Fin 4}, tFourPlus.Adj a b → D.Adj (φ.symm a).1 (φ.symm b).1 := fun h ↦ by
    have h' := φ.symm.map_rel_iff.mpr h
    simpa [induce_adj] using h'
  refine ⟨c₀, c₁, c₂,
    ⟨(φ.symm 1).2, hs₀_eq ▸ hval_ne (by decide)⟩,
    ⟨(φ.symm 2).2, hs₀_eq ▸ hval_ne (by decide)⟩,
    ⟨(φ.symm 3).2, hs₀_eq ▸ hval_ne (by decide)⟩,
    hval_ne (by decide), hval_ne (by decide), hval_ne (by decide),
    hs₀_eq ▸ hadj (by decide), hs₀_eq ▸ hadj (by decide), hs₀_eq ▸ hadj (by decide),
    hadj (by decide), hadj (by decide), hadj (by decide)⟩

private lemma exists_ordered_transitive_three {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 3) (htrans : IsTrans V D.Adj) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.Adj c b ∧ D.Adj b a ∧ D.Adj c a := by
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let x := e 0; let y := e 1; let z := e 2
  have hxy : x ≠ y := e.injective.ne (by decide)
  have hyz : y ≠ z := e.injective.ne (by decide)
  have hzx : z ≠ x := e.injective.ne (by decide)
  rcases hD.adj_or_adj hxy with h1 | h1 <;>
    rcases hD.adj_or_adj hyz with h2 | h2 <;>
    rcases hD.adj_or_adj hzx with h3 | h3
  · exact (hD.isOriented.not_adj_symm (htrans.trans x y z h1 h2) h3).elim
  · exact ⟨z, y, x, hyz.symm, hxy.symm, hzx.symm, h1, h2, h3⟩
  · exact ⟨y, x, z, hxy.symm, hzx.symm, hyz.symm, h3, h1, h2⟩
  · exact ⟨y, z, x, hyz, hzx, hxy, h3, h2, h1⟩
  · exact ⟨x, z, y, hzx.symm, hyz.symm, hxy.symm, h2, h3, h1⟩
  · exact ⟨z, x, y, hzx, hxy, hyz, h1, h3, h2⟩
  · exact ⟨x, y, z, hxy, hyz, hzx, h2, h1, h3⟩
  · exact (hD.isOriented.not_adj_symm (htrans.trans z y x h2 h1) h3).elim

private lemma injective_of_pairwise_ne_fin8 {V : Type*} (f : Fin 8 → V)
    (h : ∀ i j : Fin 8, i < j → f i ≠ f j) : Function.Injective f := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h i j hlt hij).elim
  · rfl
  · exact (h j i hgt hij.symm).elim

private lemma injective_of_pairwise_ne_fin9 {V : Type*} (f : Fin 9 → V)
    (h : ∀ i j : Fin 9, i < j → f i ≠ f j) : Function.Injective f := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h i j hlt hij).elim
  · rfl
  · exact (h j i hgt hij.symm).elim

end Helpers

/-! ### Section 1: Figures 1 & 2 ($|T_1| = 3$, $T_2 \simeq T^+_4$) -/

section FiguresOneAndTwo

/-- **Case 2, Figures 1 & 2** (`Thesis.tex` L141–204): when `|V| = 8`, `|T₁| = 3`, `T₂ ≃ T^+_4`
with source `s₀`, `dirs` has suffix `[F, T, F, T, T, F]` on edges `1..6`, and `T₂ - {s₀}` beats
both `v_3 = f₁ 2` and `v_2 = f₁ 1`, then `D` contains a spanning copy of `orientedPath 7 dirs`. -/
theorem case_two_tFourPlus_card3_figures {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 8) (dirs : Fin 7 → Bool)
    (hmax : D.maxInDegree ≤ D.maxOutDegree) (hmin : D.minInDegree = 3)
    {v : V} (hv : D.inDegree v = 3)
    (f₁ : (orientedPath 2 (sliceDirs dirs 0 2 (by omega))).Copy (D.induce (D.inNeighborSet v)))
    (hT2 : IsTFourPlus (D.induce (D.outNeighborSet v)))
    {s₀ : V} (hs₀ : s₀ ∈ D.outNeighborSet v)
    (hs₀_src : ∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj s₀ y)
    (hR_dom_3 : ∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj y (f₁ 2).1)
    (hR_dom_2 : ∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj y (f₁ 1).1)
    (hd1 : dirs 1 = false) (hd2 : dirs 2 = true) (hd3 : dirs 3 = false)
    (hd4 : dirs 4 = true) (hd5 : dirs 5 = true) (hd6 : dirs 6 = false) :
    (orientedPath 7 dirs).ContainsCopy D := by
  classical
  have : Nonempty V := ⟨v⟩
  let S₁ := D.inNeighborSet v
  let S₂ := D.outNeighborSet v
  have hdisj : Disjoint S₁ S₂ := inNeighborSet_disjoint_outNeighborSet' hD v
  have hv_not_S1 : v ∉ S₁ := hD.isLoopless.not_adj_self v
  have hv_not_S2 : v ∉ S₂ := hD.isLoopless.not_adj_self v
  have hS1_card : Fintype.card S₁ = 3 := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card' S₁, ← inDegree_eq_ncard, hv]
  obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hc01, hc12, hc20, hs0, hs1, hs2, h01, h12, h20⟩ :=
    extract_tFourPlus_decomp hD hT2 hs₀ hs₀_src
  have hne12 : ∀ x ∈ S₁, ∀ y ∈ S₂, x ≠ y := fun x hx y hy h ↦
    Set.disjoint_left.mp hdisj hx (h ▸ hy)
  have hne1v : ∀ x ∈ S₁, x ≠ v := fun x hx h ↦ hv_not_S1 (h ▸ hx)
  have hne2v : ∀ y ∈ S₂, y ≠ v := fun y hy h ↦ hv_not_S2 (h ▸ hy)
  rcases isTrans_or_iso_cycTournamentFinThree (hD.induce S₁) hS1_card with htrans | ⟨ψ⟩
  · -- **Figure 1**: `T₁` is transitive!
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hab_ne, hbc_ne, hca_ne, hcb, hba, hca⟩ :=
      exists_ordered_transitive_three (hD.induce S₁) hS1_card htrans
    rw [induce_adj] at hcb hba hca
    have hab' : a ≠ b := fun h ↦ hab_ne (Subtype.ext h)
    have hbc' : b ≠ c := fun h ↦ hbc_ne (Subtype.ext h)
    have hca' : c ≠ a := fun h ↦ hca_ne (Subtype.ext h)
    have hS1_mem : ∀ x : S₁, x = ⟨a, ha⟩ ∨ x = ⟨b, hb⟩ ∨ x = ⟨c, hc⟩ := by
      intro x
      have hcard3 : ({(⟨a, ha⟩ : S₁), ⟨b, hb⟩, ⟨c, hc⟩} : Finset S₁).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]),
          Finset.card_pair hbc_ne]
      have huniv : ({(⟨a, ha⟩ : S₁), ⟨b, hb⟩, ⟨c, hc⟩} : Finset S₁) = Finset.univ :=
        Finset.eq_univ_of_card _ (hcard3.trans hS1_card.symm)
      have hx : x ∈ ({(⟨a, ha⟩ : S₁), ⟨b, hb⟩, ⟨c, hc⟩} : Finset S₁) := huniv ▸ Finset.mem_univ x
      simpa using hx
    have hstep1 : D.Adj (f₁ 2).1 (f₁ 1).1 := by
      have hs := orientedPath_step f₁ 1
      simpa [sliceDirs_apply, hd1, orientedPathDirAdj_false, induce_adj] using hs
    cases hd0 : dirs 0
    · -- `dirs 0 = false`: `f₁ 2 → f₁ 1 → f₁ 0`, so `f₁ 2 = c`!
      have hstep0 : D.Adj (f₁ 1).1 (f₁ 0).1 := by
        have hs := orientedPath_step f₁ 0
        simpa [sliceDirs_apply, hd0, orientedPathDirAdj_false, induce_adj] using hs
      have hf2_eq_c : (f₁ 2).1 = c := by
        have hne_a : f₁ 2 ≠ ⟨a, ha⟩ := fun h ↦ by
          have : D.Adj a (f₁ 1).1 := by simpa [h] using hstep1
          rcases hS1_mem (f₁ 1) with h1 | h1 | h1
          · exact hD.isLoopless.not_adj_self a (by simpa [h1] using this)
          · exact hD.isOriented.not_adj_symm hba (by simpa [h1] using this)
          · exact hD.isOriented.not_adj_symm hca (by simpa [h1] using this)
        have hne_b : f₁ 2 ≠ ⟨b, hb⟩ := fun h ↦ by
          have hbf1 : D.Adj b (f₁ 1).1 := by simpa [h] using hstep1
          rcases hS1_mem (f₁ 1) with h1 | h1 | h1
          · have haf0 : D.Adj a (f₁ 0).1 := by simpa [h1] using hstep0
            rcases hS1_mem (f₁ 0) with h0 | h0 | h0
            · exact hD.isLoopless.not_adj_self a (by simpa [h0] using haf0)
            · exact hD.isOriented.not_adj_symm hba (by simpa [h0] using haf0)
            · exact hD.isOriented.not_adj_symm hca (by simpa [h0] using haf0)
          · exact hD.isLoopless.not_adj_self b (by simpa [h1] using hbf1)
          · exact hD.isOriented.not_adj_symm hcb (by simpa [h1] using hbf1)
        rcases hS1_mem (f₁ 2) with h | h | h
        · exact (hne_a h).elim
        · exact (hne_b h).elim
        · exact congrArg Subtype.val h
      have hc1_c : D.Adj c₁ c := hf2_eq_c ▸ hR_dom_3 c₁ hc₁
      -- Figure 1 path: `c₀, s₀, v, c₂, c₁, c, a, b` (`v₅ v₄ v v₇ v₆ v₃ v₁ v₂`)
      let p : Fin 8 → V := ![c₀, s₀, v, c₂, c₁, c, a, b]
      have hpinj : Function.Injective p := injective_of_pairwise_ne_fin8 p fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> try (exfalso; exact absurd hxy (by decide))
        all_goals dsimp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact hc₀.2
        · exact hne2v c₀ hc₀.1
        · exact hc20.symm
        · exact hc01
        · exact (hne12 c hc c₀ hc₀.1).symm
        · exact (hne12 a ha c₀ hc₀.1).symm
        · exact (hne12 b hb c₀ hc₀.1).symm
        · exact hne2v s₀ hs₀
        · exact Ne.symm hc₂.2
        · exact Ne.symm hc₁.2
        · exact (hne12 c hc s₀ hs₀).symm
        · exact (hne12 a ha s₀ hs₀).symm
        · exact (hne12 b hb s₀ hs₀).symm
        · exact (hne2v c₂ hc₂.1).symm
        · exact (hne2v c₁ hc₁.1).symm
        · exact (hne1v c hc).symm
        · exact (hne1v a ha).symm
        · exact (hne1v b hb).symm
        · exact hc12.symm
        · exact (hne12 c hc c₂ hc₂.1).symm
        · exact (hne12 a ha c₂ hc₂.1).symm
        · exact (hne12 b hb c₂ hc₂.1).symm
        · exact (hne12 c hc c₁ hc₁.1).symm
        · exact (hne12 a ha c₁ hc₁.1).symm
        · exact (hne12 b hb c₁ hc₁.1).symm
        · exact hca'
        · exact hbc'.symm
        · exact hab'
      have hvs0 : D.Adj v s₀ := hs₀
      have hvc2 : D.Adj v c₂ := hc₂.1
      exact ⟨ofOrientedPathDirAdj p hpinj fun t ↦ by
        fin_cases t <;>
          simp [p, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hs0, hvs0, hvc2, h12, hc1_c, hca, hba]⟩
    · -- `dirs 0 = true`: `f₁ 0 → f₁ 1 ← f₁ 2`, so `f₁ 1 = a` (sink of `T₁`)!
      have hstep0 : D.Adj (f₁ 0).1 (f₁ 1).1 := by
        have hs := orientedPath_step f₁ 0
        simpa [sliceDirs_apply, hd0, orientedPathDirAdj_true, induce_adj] using hs
      have hf1_eq_a : (f₁ 1).1 = a := by
        have hne_c : f₁ 1 ≠ ⟨c, hc⟩ := fun h ↦ by
          have hf0c : D.Adj (f₁ 0).1 c := by simpa [h] using hstep0
          rcases hS1_mem (f₁ 0) with h0 | h0 | h0
          · exact hD.isOriented.not_adj_symm hca (by simpa [h0] using hf0c)
          · exact hD.isOriented.not_adj_symm hcb (by simpa [h0] using hf0c)
          · exact hD.isLoopless.not_adj_self c (by simpa [h0] using hf0c)
        have hne_b : f₁ 1 ≠ ⟨b, hb⟩ := fun h ↦ by
          have hf0b : D.Adj (f₁ 0).1 b := by simpa [h] using hstep0
          have hf2b : D.Adj (f₁ 2).1 b := by simpa [h] using hstep1
          have h0c : f₁ 0 = ⟨c, hc⟩ := by
            rcases hS1_mem (f₁ 0) with h0 | h0 | h0
            · exact (hD.isOriented.not_adj_symm hba (by simpa [h0] using hf0b)).elim
            · exact (hD.isLoopless.not_adj_self b (by simpa [h0] using hf0b)).elim
            · exact h0
          have h2c : f₁ 2 = ⟨c, hc⟩ := by
            rcases hS1_mem (f₁ 2) with h2 | h2 | h2
            · exact (hD.isOriented.not_adj_symm hba (by simpa [h2] using hf2b)).elim
            · exact (hD.isLoopless.not_adj_self b (by simpa [h2] using hf2b)).elim
            · exact h2
          exact absurd (f₁.injective (h0c.trans h2c.symm)) (by decide)
        rcases hS1_mem (f₁ 1) with h | h | h
        · exact congrArg Subtype.val h
        · exact (hne_b h).elim
        · exact (hne_c h).elim
      have hR_a : ∀ y ∈ S₂ \ {s₀}, D.Adj y a := fun y hy ↦ hf1_eq_a ▸ hR_dom_2 y hy
      have hbuild_cyc : ∀ d₀ d₁ d₂ : V,
          d₀ ∈ S₂ \ {s₀} → d₁ ∈ S₂ \ {s₀} → d₂ ∈ S₂ \ {s₀} →
          d₀ ≠ d₁ → d₁ ≠ d₂ → d₂ ≠ d₀ →
          D.Adj s₀ d₀ → D.Adj d₁ d₂ → D.Adj d₁ c →
          (orientedPath 7 dirs).ContainsCopy D := by
        intro d₀ d₁ d₂ hd₀ hd₁' hd₂' hd01 hd12 hd20 hsd0 h12' hd1c
        let p : Fin 8 → V := ![s₀, d₀, v, d₂, d₁, c, a, b]
        have hpinj : Function.Injective p := injective_of_pairwise_ne_fin8 p fun x y hxy ↦ by
          fin_cases x <;> fin_cases y <;> try (exfalso; exact absurd hxy (by decide))
          all_goals dsimp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact Ne.symm hd₀.2
          · exact hne2v s₀ hs₀
          · exact Ne.symm hd₂'.2
          · exact Ne.symm hd₁'.2
          · exact (hne12 c hc s₀ hs₀).symm
          · exact (hne12 a ha s₀ hs₀).symm
          · exact (hne12 b hb s₀ hs₀).symm
          · exact hne2v d₀ hd₀.1
          · exact hd20.symm
          · exact hd01
          · exact (hne12 c hc d₀ hd₀.1).symm
          · exact (hne12 a ha d₀ hd₀.1).symm
          · exact (hne12 b hb d₀ hd₀.1).symm
          · exact (hne2v d₂ hd₂'.1).symm
          · exact (hne2v d₁ hd₁'.1).symm
          · exact (hne1v c hc).symm
          · exact (hne1v a ha).symm
          · exact (hne1v b hb).symm
          · exact hd12.symm
          · exact (hne12 c hc d₂ hd₂'.1).symm
          · exact (hne12 a ha d₂ hd₂'.1).symm
          · exact (hne12 b hb d₂ hd₂'.1).symm
          · exact (hne12 c hc d₁ hd₁'.1).symm
          · exact (hne12 a ha d₁ hd₁'.1).symm
          · exact (hne12 b hb d₁ hd₁'.1).symm
          · exact hca'
          · exact hbc'.symm
          · exact hab'
        have hvd0 : D.Adj v d₀ := hd₀.1
        have hvd2 : D.Adj v d₂ := hd₂'.1
        exact ⟨ofOrientedPathDirAdj p hpinj fun t ↦ by
          fin_cases t <;>
            simp [p, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hsd0, hvd0, hvd2, h12', hd1c, hca, hba]⟩
      by_cases h_c1c : D.Adj c₁ c
      · exact hbuild_cyc c₀ c₁ c₂ hc₀ hc₁ hc₂ hc01 hc12 hc20 hs0 h12 h_c1c
      · by_cases h_c0c : D.Adj c₀ c
        · exact hbuild_cyc c₂ c₀ c₁ hc₂ hc₀ hc₁ hc20 hc01 hc12 hs2 h01 h_c0c
        · have hcc0 : D.Adj c c₀ := (hD.adj_or_adj (hne12 c hc c₀ hc₀.1)).resolve_right h_c0c
          have hcc1 : D.Adj c c₁ := (hD.adj_or_adj (hne12 c hc c₁ hc₁.1)).resolve_right h_c1c
          let p : Fin 8 → V := ![s₀, c₀, c, c₁, v, c₂, a, b]
          have hpinj : Function.Injective p := injective_of_pairwise_ne_fin8 p fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;> try (exfalso; exact absurd hxy (by decide))
            all_goals dsimp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · exact Ne.symm hc₀.2
            · exact (hne12 c hc s₀ hs₀).symm
            · exact Ne.symm hc₁.2
            · exact hne2v s₀ hs₀
            · exact Ne.symm hc₂.2
            · exact (hne12 a ha s₀ hs₀).symm
            · exact (hne12 b hb s₀ hs₀).symm
            · exact (hne12 c hc c₀ hc₀.1).symm
            · exact hc01
            · exact hne2v c₀ hc₀.1
            · exact hc20.symm
            · exact (hne12 a ha c₀ hc₀.1).symm
            · exact (hne12 b hb c₀ hc₀.1).symm
            · exact hne12 c hc c₁ hc₁.1
            · exact hne1v c hc
            · exact hne12 c hc c₂ hc₂.1
            · exact hca'
            · exact hbc'.symm
            · exact hne2v c₁ hc₁.1
            · exact hc12
            · exact (hne12 a ha c₁ hc₁.1).symm
            · exact (hne12 b hb c₁ hc₁.1).symm
            · exact (hne2v c₂ hc₂.1).symm
            · exact (hne1v a ha).symm
            · exact (hne1v b hb).symm
            · exact (hne12 a ha c₂ hc₂.1).symm
            · exact (hne12 b hb c₂ hc₂.1).symm
            · exact hab'
          have hvc1 : D.Adj v c₁ := hc₁.1
          have hvc2 : D.Adj v c₂ := hc₂.1
          exact ⟨ofOrientedPathDirAdj p hpinj fun t ↦ by
            fin_cases t <;>
              simp [p, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hs0, hcc0, hcc1, hvc1, hvc2,
                hR_a c₂ hc₂, hba]⟩
  · -- **Figure 2**: `T₁ ≃ cycTournamentFinThree`!
    obtain ⟨ψ'⟩ := ψ
    have hex1 : (D.induce S₁).IsGrunbaumException :=
      ψ'.isGrunbaumException_iff.mpr isGrunbaumException_cycTournamentFinThree
    have hnot_ad : ¬ (orientedPath 2 (sliceDirs dirs 0 2 (by omega))).IsAntiDirected := fun had ↦
      hex1.not_containsCopy_orientedPath_of_isAntiDirected had (by omega) ⟨f₁⟩
    have hd0 : dirs 0 = false := by
      cases h0 : dirs 0
      · rfl
      · exfalso; apply hnot_ad
        rw [isAntiDirected_orientedPath_iff]
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp [sliceDirs_apply, h0, hd1]
    let x₁ := (f₁ 0).1; let x₂ := (f₁ 1).1; let x₃ := (f₁ 2).1
    have hx12_ne : x₁ ≠ x₂ := fun h ↦ absurd (f₁.injective (Subtype.ext h)) (by decide)
    have hx23_ne : x₂ ≠ x₃ := fun h ↦ absurd (f₁.injective (Subtype.ext h)) (by decide)
    have hx31_ne : x₃ ≠ x₁ := fun h ↦ absurd (f₁.injective (Subtype.ext h)) (by decide)
    have hx3_x2 : D.Adj x₃ x₂ := by
      have hs := orientedPath_step f₁ 1
      simpa [sliceDirs_apply, hd1, orientedPathDirAdj_false, induce_adj] using hs
    have hx1_x3 : D.Adj x₁ x₃ := by
      refine (hD.adj_or_adj hx31_ne.symm).resolve_right fun h31 ↦ ?_
      have h2out : 2 ≤ (D.induce S₁).outDegree (f₁ 2) := by
        rw [outDegree_eq_card_filter]
        have hsub : ({f₁ 0, f₁ 1} : Finset S₁) ⊆
            Finset.univ.filter (fun u ↦ (D.induce S₁).Adj (f₁ 2) u) := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · simp only [mem_filter, mem_univ, true_and, induce_adj]; exact h31
          · simp only [mem_filter, mem_univ, true_and, induce_adj]; exact hx3_x2
        calc 2 = ({f₁ 0, f₁ 1} : Finset S₁).card :=
              (Finset.card_pair (f₁.injective.ne (by decide))).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hbal' := hex1.two_mul_outDegree_add_one (f₁ 2)
      omega
    -- `x₂` has 4 in-neighbors `{x₃, c₀, c₁, c₂}` and `D.inDegree x₂ ≤ 4`, so `x₂ → s₀`!
    have hx2_s0 : D.Adj x₂ s₀ := by
      have hne : x₂ ≠ s₀ := hne12 x₂ (f₁ 1).2 s₀ hs₀
      refine (hD.adj_or_adj hne).resolve_right fun hsx2 ↦ ?_
      have hsub : ({x₃, c₀, c₁, c₂, s₀} : Finset V) ⊆
          Finset.univ.filter (fun u ↦ D.Adj u x₂) := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        simp only [mem_filter, mem_univ, true_and]
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact hx3_x2
        · exact hR_dom_2 _ hc₀
        · exact hR_dom_2 _ hc₁
        · exact hR_dom_2 _ hc₂
        · exact hsx2
      have hc0_ne_s0 : c₀ ≠ s₀ := hc₀.2
      have hc1_ne_s0 : c₁ ≠ s₀ := hc₁.2
      have hc2_ne_s0 : c₂ ≠ s₀ := hc₂.2
      have hc5 : ({x₃, c₀, c₁, c₂, s₀} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by
              simp [hne12 x₃ (f₁ 2).2 c₀ hc₀.1, hne12 x₃ (f₁ 2).2 c₁ hc₁.1,
                hne12 x₃ (f₁ 2).2 c₂ hc₂.1, hne12 x₃ (f₁ 2).2 s₀ hs₀]),
          Finset.card_insert_of_notMem (by simp [hc01, hc20.symm, hc0_ne_s0]),
          Finset.card_insert_of_notMem (by simp [hc12, hc1_ne_s0]),
          Finset.card_pair hc2_ne_s0]
      have h5le : 5 ≤ D.inDegree x₂ := by
        rw [inDegree_eq_card_filter]; exact hc5 ▸ Finset.card_le_card hsub
      have hle4 : D.inDegree x₂ ≤ 4 := by
        have h1 := D.inDegree_le_maxInDegree x₂
        have h2 := hD.minInDegree_add_maxOutDegree
        omega
      omega
    -- Figure 2 path: `c₂, c₁, c₀, x₃, x₁, v, s₀, x₂` matches `[F, F, T, F, T, T, F]`!
    let p : Fin 8 → V := ![c₂, c₁, c₀, x₃, x₁, v, s₀, x₂]
    have hpinj : Function.Injective p := injective_of_pairwise_ne_fin8 p fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> try (exfalso; exact absurd hxy (by decide))
      all_goals dsimp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact hc12.symm
      · exact hc20
      · exact (hne12 x₃ (f₁ 2).2 c₂ hc₂.1).symm
      · exact (hne12 x₁ (f₁ 0).2 c₂ hc₂.1).symm
      · exact hne2v c₂ hc₂.1
      · exact hc₂.2
      · exact (hne12 x₂ (f₁ 1).2 c₂ hc₂.1).symm
      · exact hc01.symm
      · exact (hne12 x₃ (f₁ 2).2 c₁ hc₁.1).symm
      · exact (hne12 x₁ (f₁ 0).2 c₁ hc₁.1).symm
      · exact hne2v c₁ hc₁.1
      · exact hc₁.2
      · exact (hne12 x₂ (f₁ 1).2 c₁ hc₁.1).symm
      · exact (hne12 x₃ (f₁ 2).2 c₀ hc₀.1).symm
      · exact (hne12 x₁ (f₁ 0).2 c₀ hc₀.1).symm
      · exact hne2v c₀ hc₀.1
      · exact hc₀.2
      · exact (hne12 x₂ (f₁ 1).2 c₀ hc₀.1).symm
      · exact hx31_ne
      · exact hne1v x₃ (f₁ 2).2
      · exact hne12 x₃ (f₁ 2).2 s₀ hs₀
      · exact hx23_ne.symm
      · exact hne1v x₁ (f₁ 0).2
      · exact hne12 x₁ (f₁ 0).2 s₀ hs₀
      · exact hx12_ne
      · exact (hne2v s₀ hs₀).symm
      · exact (hne1v x₂ (f₁ 1).2).symm
      · exact (hne12 x₂ (f₁ 1).2 s₀ hs₀).symm
    have hc0x3 : D.Adj c₀ x₃ := hR_dom_3 c₀ hc₀
    have hx1v : D.Adj x₁ v := (f₁ 0).2
    have hvs0 : D.Adj v s₀ := hs₀
    exact ⟨ofOrientedPathDirAdj p hpinj fun t ↦ by
      fin_cases t <;>
        simp [p, hd0, hd1, hd2, hd3, hd4, hd5, hd6, h12, h01, hc0x3, hx1_x3, hx1v, hvs0, hx2_s0]⟩

end FiguresOneAndTwo

/-! ### Section 2: Figure 3 ($|T_1| = 4$, $T_1 \simeq \overline{T^+_4}$, $T_2 \simeq T^+_4$) -/

section FigureThree

/-- **Case 2, Figure 3** (`Thesis.tex` L206–248): when `|T₁| = 4`, `T₁.reverse ≃ T^+_4`,
`T₂ ≃ T^+_4` with source `s₀`, `dirs = ![true, false, false, true, false, true, true, false]`, and
`T₂ - {s₀}` beats `v_3 = f₁ 2`, then `D` contains a spanning copy of `orientedPath 8 dirs`. -/
theorem case_two_tFourPlus_card4_figure3 {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (dirs : Fin 8 → Bool)
    {v : V} (hv : D.inDegree v = 4)
    (f₁ : (orientedPath 3 (sliceDirs dirs 0 3 (by omega))).Copy (D.induce (D.inNeighborSet v)))
    (hT1 : IsTFourPlus (D.induce (D.inNeighborSet v)).reverse)
    (hT2 : IsTFourPlus (D.induce (D.outNeighborSet v)))
    {s₀ : V} (hs₀ : s₀ ∈ D.outNeighborSet v)
    (hs₀_src : ∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj s₀ y)
    (hR_dom_3 : ∀ y ∈ D.outNeighborSet v \ {s₀}, D.Adj y (f₁ 2).1)
    (hdirs : dirs = ![true, false, false, true, false, true, true, false]) :
    (orientedPath 8 dirs).ContainsCopy D := by
  classical
  let S₁ := D.inNeighborSet v
  let S₂ := D.outNeighborSet v
  have hdisj : Disjoint S₁ S₂ := inNeighborSet_disjoint_outNeighborSet' hD v
  have hv_not_S1 : v ∉ S₁ := hD.isLoopless.not_adj_self v
  have hv_not_S2 : v ∉ S₂ := hD.isLoopless.not_adj_self v
  have hS1_card : Fintype.card S₁ = 4 := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card' S₁, ← inDegree_eq_ncard, hv]
  obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hc01, hc12, hc20, hs0, hs1, hs2, h01, h12, h20⟩ :=
    extract_tFourPlus_decomp hD hT2 hs₀ hs₀_src
  obtain ⟨a, ha_out0, _⟩ :=
    (isTFourPlus_reverse_iff_exists_sink_induce_cyc hS1_card (hD.induce S₁)).mp hT1
  have hstep0 : (D.induce S₁).Adj (f₁ 0) (f₁ 1) := by
    have hs := orientedPath_step f₁ 0
    simpa [sliceDirs_apply, hdirs, orientedPathDirAdj_true] using hs
  have hstep1 : (D.induce S₁).Adj (f₁ 2) (f₁ 1) := by
    have hs := orientedPath_step f₁ 1
    simpa [sliceDirs_apply, hdirs, orientedPathDirAdj_false] using hs
  have hstep2 : (D.induce S₁).Adj (f₁ 3) (f₁ 2) := by
    have hs := orientedPath_step f₁ 2
    simpa [sliceDirs_apply, hdirs, orientedPathDirAdj_false] using hs
  have hno_out : ∀ x : S₁, ¬ (D.induce S₁).Adj a x := outDegree_eq_zero_iff.mp ha_out0
  have hf1_bij : Function.Bijective f₁ :=
    (Fintype.bijective_iff_injective_and_card f₁).mpr
      ⟨f₁.injective, by rw [Fintype.card_fin, hS1_card]⟩
  obtain ⟨t, ht⟩ := hf1_bij.2 a
  have hf1_eq_a : f₁ 1 = a := by
    fin_cases t
    · exact (hno_out (f₁ 1) (ht ▸ hstep0)).elim
    · exact ht
    · exact (hno_out (f₁ 1) (ht ▸ hstep1)).elim
    · exact (hno_out (f₁ 2) (ht ▸ hstep2)).elim
  have h3_to_1 : D.Adj (f₁ 3).1 (f₁ 1).1 := by
    have hne : f₁ 3 ≠ f₁ 1 := f₁.injective.ne (by decide)
    have h := ((hD.induce S₁).adj_or_adj hne).resolve_right
      (fun h ↦ hno_out (f₁ 3) (hf1_eq_a ▸ h))
    exact induce_adj.mp h
  have h3_to_2 : D.Adj (f₁ 3).1 (f₁ 2).1 := induce_adj.mp hstep2
  have hne12 : ∀ x ∈ S₁, ∀ y ∈ S₂, x ≠ y := fun x hx y hy h ↦
    Set.disjoint_left.mp hdisj hx (h ▸ hy)
  have hne1v : ∀ x ∈ S₁, x ≠ v := fun x hx h ↦ hv_not_S1 (h ▸ hx)
  have hne2v : ∀ y ∈ S₂, y ≠ v := fun y hy h ↦ hv_not_S2 (h ▸ hy)
  let x₀ := (f₁ 0).1; let x₁ := (f₁ 1).1; let x₂ := (f₁ 2).1; let x₃ := (f₁ 3).1
  have hx_ne : ∀ {i j : Fin 4}, i ≠ j → (f₁ i).1 ≠ (f₁ j).1 := fun hij h ↦
    hij (f₁.injective (Subtype.ext h))
  let p : Fin 9 → V := ![x₀, v, x₁, x₃, x₂, c₀, c₁, c₂, s₀]
  have hpinj : Function.Injective p := injective_of_pairwise_ne_fin9 p fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
    all_goals dsimp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact hne1v x₀ (f₁ 0).2
    · exact hx_ne (by decide)
    · exact hx_ne (by decide)
    · exact hx_ne (by decide)
    · exact hne12 x₀ (f₁ 0).2 c₀ hc₀.1
    · exact hne12 x₀ (f₁ 0).2 c₁ hc₁.1
    · exact hne12 x₀ (f₁ 0).2 c₂ hc₂.1
    · exact hne12 x₀ (f₁ 0).2 s₀ hs₀
    · exact (hne1v x₁ (f₁ 1).2).symm
    · exact (hne1v x₃ (f₁ 3).2).symm
    · exact (hne1v x₂ (f₁ 2).2).symm
    · exact (hne2v c₀ hc₀.1).symm
    · exact (hne2v c₁ hc₁.1).symm
    · exact (hne2v c₂ hc₂.1).symm
    · exact (hne2v s₀ hs₀).symm
    · exact hx_ne (by decide)
    · exact hx_ne (by decide)
    · exact hne12 x₁ (f₁ 1).2 c₀ hc₀.1
    · exact hne12 x₁ (f₁ 1).2 c₁ hc₁.1
    · exact hne12 x₁ (f₁ 1).2 c₂ hc₂.1
    · exact hne12 x₁ (f₁ 1).2 s₀ hs₀
    · exact hx_ne (by decide)
    · exact hne12 x₃ (f₁ 3).2 c₀ hc₀.1
    · exact hne12 x₃ (f₁ 3).2 c₁ hc₁.1
    · exact hne12 x₃ (f₁ 3).2 c₂ hc₂.1
    · exact hne12 x₃ (f₁ 3).2 s₀ hs₀
    · exact hne12 x₂ (f₁ 2).2 c₀ hc₀.1
    · exact hne12 x₂ (f₁ 2).2 c₁ hc₁.1
    · exact hne12 x₂ (f₁ 2).2 c₂ hc₂.1
    · exact hne12 x₂ (f₁ 2).2 s₀ hs₀
    · exact hc01
    · exact hc20.symm
    · exact hc₀.2
    · exact hc12
    · exact hc₁.2
    · exact hc₂.2
  have hx0v : D.Adj x₀ v := (f₁ 0).2
  have hx1v : D.Adj x₁ v := (f₁ 1).2
  exact ⟨ofOrientedPathDirAdj p hpinj fun t ↦ by
    fin_cases t <;>
      simp [p, x₀, x₁, x₂, x₃, hdirs, hx0v, hx1v, h3_to_1, h3_to_2,
        hR_dom_3 c₀ hc₀, h01, h12, hs2]⟩

end FigureThree

end Papers.arxiv_2011_14394
