module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_SplittingPrimeAux

/-!
# Prime-Splitting Case (a2)/(d) Inversion and Case (b.III) Classification

Provides the 4-way module classification `prime_module_remove_classify` for Case (b.III.C) and the
Case-2 (rule-inside-`P(M)`) inversion `prime_inside_step_classify` (Section 6 / Appendix A of
Acclavio, Horne, and Straßburger 2022). All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

public section

/-- Classifies any nonempty module `U` of `parGraph B₁ (skeletonCompose P M)` that does NOT
contain all of `skeletonCompose P M`, yielding the four cases of Case (b.III.C). -/
theorem prime_module_remove_classify {n : ℕ} {P : SimpleGraph (Fin n)} {M : Fin n → Graph}
    (hn : 2 ≤ n) (hPne : P ≠ ⊥) (hP : P.IsPrimeGraph) (hM : ∀ i, 0 < (M i).card)
    {B₁ : Graph} {U : Set (Fin (parGraph B₁ (skeletonCompose P M)).card)}
    (hUmod : IsModule (parGraph B₁ (skeletonCompose P M)) U)
    (hUne : U.Nonempty)
    (hNotFullZ : ∃ z : Fin (skeletonCompose P M).card,
      (SimpleGraph.FinVertexLabeledGraph.parIso B₁ (skeletonCompose P M)).symm (.inr z) ∉ U) :
    (∃ (B₁_rem : Graph) (R_B : Set (Fin B₁_rem.card)),
      GraphEquiv B₁ (contextPlug B₁_rem R_B ((parGraph B₁ (skeletonCompose P M)).induce U)) ∧
      GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce Uᶜ)
        (parGraph B₁_rem (skeletonCompose P M))) ∨
    (∃ m : Fin n,
      GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce U) (M m) ∧
      GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce Uᶜ)
        (parGraph B₁ (skeletonCompose P (Function.update M m unitGraph)))) ∨
    (∃ (m : Fin n) (M'_m : Graph) (R_m : Set (Fin M'_m.card)),
      0 < M'_m.card ∧
      GraphEquiv (M m) (contextPlug M'_m R_m ((parGraph B₁ (skeletonCompose P M)).induce U)) ∧
      GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce Uᶜ)
        (parGraph B₁ (skeletonCompose P (Function.update M m M'_m)))) ∨
    (∃ (h2 : n = 2), P = ⊤ ∧
      ∃ (M₀'' M₀' M₁'' M₁' : Graph),
        GraphEquiv (M ⟨0, by omega⟩) (tensGraph M₀'' M₀') ∧
        GraphEquiv (M ⟨1, by omega⟩) (tensGraph M₁'' M₁') ∧
        GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce U) (tensGraph M₀' M₁') ∧
        0 < (tensGraph M₀'' M₁'').card ∧
        GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce Uᶜ)
          (parGraph B₁ (tensGraph M₀'' M₁''))) := by
  classical
  let Z := skeletonCompose P M
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso B₁ Z
  have hZconn : Z.graph.Connected := prime_compose_connected hn P hPne hP M hM
  let U_Z : Set (Fin Z.card) := {z | ePar.symm (.inr z) ∈ U}
  by_cases hUZ_ne : U_Z.Nonempty
  · -- `U` meets `Z`. Since `Z` is connected and `hNotFullZ` holds, `U` CANNOT meet `B₁`!
    have hU_sub_Z : ∀ v ∈ U, ∃ z : Fin Z.card, ePar v = .inr z := by
      intro v hv
      rcases hv' : ePar v with b | z
      · exfalso
        rcases hUZ_ne with ⟨z₁, hz₁⟩
        rcases hNotFullZ with ⟨z₂, hz₂⟩
        obtain ⟨p⟩ := hZconn z₁ z₂
        -- Walk from `z₁ ∈ U_Z` to `z₂ ∉ U_Z` has an edge `(za, zb)` with `za ∈ U_Z, zb ∉ U_Z`.
        have hEdge : ∃ za zb : Fin Z.card, za ∈ U_Z ∧ zb ∉ U_Z ∧ Z.graph.Adj za zb := by
          induction p with
          | nil => exact absurd hz₁ hz₂
          | @cons a b c hab _ ih =>
            by_cases hb : b ∈ U_Z
            · exact ih hb hz₂
            · exact ⟨a, b, hz₁, hb, hab⟩
        rcases hEdge with ⟨za, zb, hza, hzb, hadj⟩
        have hadjPar : (parGraph B₁ Z).graph.Adj (ePar.symm (.inr zb)) (ePar.symm (.inr za)) := by
          rw [ePar.symm.map_adj_iff]; exact hadj.symm
        have hadjV : (parGraph B₁ Z).graph.Adj (ePar.symm (.inr zb)) v :=
          (hUmod hzb hza hv).mp hadjPar
        have h' := (ePar.map_adj_iff (u := ePar.symm (.inr zb)) (v := v)).mpr hadjV
        rw [ePar.apply_symm_apply, hv'] at h'
        simp at h'
      · exact ⟨z, rfl⟩
    -- Therefore `U` corresponds to a nonempty proper module `U_Z` of `Z = P(M)`!
    have hUZ_mod : IsModule Z U_Z := by
      intro z hz x y hx hy
      have hz' : ePar.symm (.inr z) ∉ U := hz
      have h1 := hUmod hz' hx hy
      rw [ePar.symm.map_adj_iff, ePar.symm.map_adj_iff] at h1
      exact h1
    have hUZ_prop : U_Z ≠ Set.univ := by
      intro huniv; rcases hNotFullZ with ⟨z, hz⟩
      have : z ∈ U_Z := by rw [huniv]; exact Set.mem_univ z
      exact hz this
    have hU_eq_ind : GraphEquiv ((parGraph B₁ Z).induce U) (Z.induce U_Z) := by
      let eI1 := SimpleGraph.FinVertexLabeledGraph.induceIso (parGraph B₁ Z) U
      let eI2 := SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Z
      let f : {v : Fin (parGraph B₁ Z).card // v ∈ U} → {z : Fin Z.card // z ∈ U_Z} := fun v ↦
        match h : ePar v.1 with
        | .inl b => absurd (by rcases hU_sub_Z v.1 v.2 with ⟨z, hz⟩; rw [h] at hz; cases hz)
            False.elim
        | .inr z => ⟨z, by change ePar.symm (.inr z) ∈ U; rw [← h,
          ePar.symm_apply_apply]; exact v.2⟩
      let g : {z : Fin Z.card // z ∈ U_Z} → {v : Fin (parGraph B₁ Z).card // v ∈ U} := fun z ↦
        ⟨ePar.symm (.inr z.1), z.2⟩
      have hf_eq : ∀ v : {v // v ∈ U}, ePar.symm (.inr (f v).1) = v.1 := by
        intro v; dsimp only [f]
        split
        · rename_i b hb; rcases hU_sub_Z v.1 v.2 with ⟨z, hz⟩; rw [hb] at hz; cases hz
        · rename_i z hz; rw [← hz, ePar.symm_apply_apply]
      have hL : Function.LeftInverse g f := fun v ↦ Subtype.ext (hf_eq v)
      have hR : Function.RightInverse g f := fun z ↦ by
        apply Subtype.ext; dsimp only [g, f]
        split
        · rename_i b hb; rw [ePar.apply_symm_apply] at hb; cases hb
        · rename_i z' hz'; rw [ePar.apply_symm_apply] at hz'; exact (Sum.inr.inj hz').symm
      exact ⟨eI1.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
        (fun {u v} ↦ by
          change Z.graph.Adj (f u).1 (f v).1 ↔ (parGraph B₁ Z).graph.Adj u.1 v.1
          rw [← hf_eq u, ← hf_eq v, ePar.symm.map_adj_iff]; rfl)
        (fun u ↦ by
          change Z.label (f u).1 = (parGraph B₁ Z).label u.1
          have hl : (parGraph B₁ Z).label u.1 =
              (B₁.toLabeledGraph.par Z.toLabeledGraph).label (ePar u.1) := (ePar.map_label u.1).symm
          rw [hl, ← hf_eq u, ePar.apply_symm_apply]; rfl)).trans eI2.symm)⟩
    have hUc_eq_par : GraphEquiv ((parGraph B₁ Z).induce Uᶜ) (parGraph B₁ (Z.induce U_Zᶜ)) := by
      have hSet : Uᶜ = {v | (ePar v).elim (fun _ ↦ True) (· ∈ U_Zᶜ)} := by
        ext v
        change v ∉ U ↔ (ePar v).elim (fun _ ↦ True) (· ∈ U_Zᶜ)
        rcases hv : ePar v with b | z
        · simp only [Sum.elim_inl, iff_true]
          intro hvU; rcases hU_sub_Z v hvU with ⟨z, hz⟩; rw [hv] at hz; cases hz
        · have hEq : ePar.symm (.inr z) = v := by rw [← hv, ePar.symm_apply_apply]
          change v ∉ U ↔ ePar.symm (.inr z) ∉ U
          rw [hEq]
      exact ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
        (fun v ↦ by change v ∈ Uᶜ ↔ v ∈ _; rw [hSet])).trans
        (par_induce_right_iso B₁ Z U_Zᶜ)⟩
    -- Helper: handle the case where `U_Z` is contained in a single fiber `m : Fin n`!
    have hInFiber : (∃ m : Fin n, ∀ z ∈ U_Z,
        (SimpleGraph.FinVertexLabeledGraph.composeIso P M z).1 = m) →
        (∃ m : Fin n,
          GraphEquiv ((parGraph B₁ Z).induce U) (M m) ∧
          GraphEquiv ((parGraph B₁ Z).induce Uᶜ)
            (parGraph B₁ (skeletonCompose P (Function.update M m unitGraph)))) ∨
        (∃ (m : Fin n) (M'_m : Graph) (R_m : Set (Fin M'_m.card)),
          0 < M'_m.card ∧
          GraphEquiv (M m) (contextPlug M'_m R_m ((parGraph B₁ Z).induce U)) ∧
          GraphEquiv ((parGraph B₁ Z).induce Uᶜ)
            (parGraph B₁ (skeletonCompose P (Function.update M m M'_m)))) := by
      rintro ⟨m, hm⟩
      let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P M
      let U_m : Set (Fin (M m).card) := {u | eC.symm ⟨m, u⟩ ∈ U_Z}
      have hUm_mod : IsModule (M m) U_m := by
        intro u hu x y hx hy
        have h1 := hUZ_mod hu hx hy
        rw [eC.symm.map_adj_iff, eC.symm.map_adj_iff] at h1
        simpa [SimpleGraph.LabeledGraph.compose_adj] using h1
      have hSigMk : ∀ (p : Σ i : Fin n, Fin (M i).card) (hp : p.1 = m),
          (⟨m, Fin.cast (by rw [hp]) p.2⟩ : Σ i : Fin n, Fin (M i).card) = p := by
        rintro ⟨i, u⟩ rfl; rfl
      have hZU_eq_Mm : GraphEquiv (Z.induce U_Z) ((M m).induce U_m) := by
        let eI1 := SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Z
        let eI2 := SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_m
        let f : {z : Fin Z.card // z ∈ U_Z} → {u : Fin (M m).card // u ∈ U_m} := fun z ↦
          ⟨Fin.cast (by rw [hm z.1 z.2]) (eC z.1).2, by
            change eC.symm ⟨m, Fin.cast (by rw [hm z.1 z.2]) (eC z.1).2⟩ ∈ U_Z
            rw [hSigMk (eC z.1) (hm z.1 z.2), eC.symm_apply_apply]; exact z.2⟩
        let g : {u : Fin (M m).card // u ∈ U_m} → {z : Fin Z.card // z ∈ U_Z} := fun u ↦
          ⟨eC.symm ⟨m, u.1⟩, u.2⟩
        have hL : Function.LeftInverse g f := fun z ↦ by
          apply Subtype.ext; dsimp only [g, f]
          rw [hSigMk (eC z.1) (hm z.1 z.2), eC.symm_apply_apply]
        have hR : Function.RightInverse g f := fun u ↦ by
          apply Subtype.ext; dsimp only [g, f]
          have h1 : (eC (eC.symm ⟨m, u.1⟩)).1 = m := by rw [eC.apply_symm_apply]
          have h2 : Fin.cast (by rw [h1]) (eC (eC.symm ⟨m, u.1⟩)).2 = u.1 := by
            revert h1; rw [eC.apply_symm_apply]; intro _; rfl
          exact h2
        exact ⟨eI1.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
          (fun {z₁ z₂} ↦ by
            change (M m).graph.Adj (f z₁).1 (f z₂).1 ↔ Z.graph.Adj z₁.1 z₂.1
            have h1 : eC.symm ⟨m, (f z₁).1⟩ = z₁.1 := congrArg Subtype.val (hL z₁)
            have h2 : eC.symm ⟨m, (f z₂).1⟩ = z₂.1 := congrArg Subtype.val (hL z₂)
            rw [← h1, ← h2, eC.symm.map_adj_iff]; simp)
          (fun z ↦ by
            change (M m).label (f z).1 = Z.label z.1
            have h1 : eC.symm ⟨m, (f z).1⟩ = z.1 := congrArg Subtype.val (hL z)
            rw [← h1]
            exact (eC.symm.map_label ⟨m, (f z).1⟩).symm)).trans eI2.symm)⟩
      have hZc_eq : GraphEquiv (Z.induce U_Zᶜ)
          (skeletonCompose P (Function.update M m ((M m).induce U_mᶜ))) := by
        have hSet : U_Zᶜ = {v | ∀ h : (eC v).1 = m, Fin.cast (by rw [h]) (eC v).2 ∉ U_m} := by
          ext v; simp only [Set.mem_compl_iff]
          constructor
          · intro hv h hmem
            change eC.symm ⟨m, _⟩ ∈ U_Z at hmem
            rw [hSigMk (eC v) h, eC.symm_apply_apply] at hmem; exact hv hmem
          · intro hall hv
            have h := hm v hv
            apply hall h
            change eC.symm ⟨m, _⟩ ∈ U_Z
            rw [hSigMk (eC v) h, eC.symm_apply_apply]; exact hv
        exact ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl Z)
          (fun v ↦ by change v ∈ U_Zᶜ ↔ v ∈ _; rw [hSet])).trans
          (compose_induce_fiber_iso P M m U_m)⟩
      by_cases hUm_univ : U_m = Set.univ
      · -- Subcase: `N ℓ = M m`!
        left
        have eMm_ind : GraphIso ((M m).induce U_m) (M m) := by
          let eI := SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_m
          exact eI.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv
            { toFun := fun x ↦ x.1
              invFun := fun u ↦ ⟨u, hUm_univ ▸ Set.mem_univ u⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
            (fun {_ _} ↦ Iff.rfl) (fun _ ↦ rfl))
        have hCompEmpty : ((M m).induce U_mᶜ).card = 0 := by
          by_contra hne
          have u : Fin ((M m).induce U_mᶜ).card := ⟨0, Nat.pos_of_ne_zero hne⟩
          have hu := (SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ u).2
          set x := (SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ u).1
          have hmem : x ∈ U_m := by rw [hUm_univ]; exact Set.mem_univ x
          exact hu hmem
        have eCompZero : GraphIso ((M m).induce U_mᶜ) unitGraph := isoEmptyOfCardZero hCompEmpty
        have eFam : ∀ i : Fin n, GraphIso (Function.update M m ((M m).induce U_mᶜ) i)
            (Function.update M m unitGraph i) := fun i ↦
          if hi : i = m then
            (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hi, Function.update_self])).trans
              (eCompZero.trans
                (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hi, Function.update_self])))
          else
            SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
              (by rw [Function.update_of_ne hi, Function.update_of_ne hi])
        have eUpd : GraphIso (skeletonCompose P (Function.update M m ((M m).induce U_mᶜ)))
            (skeletonCompose P (Function.update M m unitGraph)) :=
          SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := P)) eFam
        rcases hU_eq_ind with ⟨e1⟩
        rcases hZU_eq_Mm with ⟨e2⟩
        rcases hUc_eq_par with ⟨e3⟩
        rcases hZc_eq with ⟨e4⟩
        exact ⟨m, ⟨e1.trans (e2.trans eMm_ind)⟩,
          ⟨e3.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl B₁) (e4.trans eUpd))⟩⟩
      · -- Subcase: `N ℓ ⊊ M m`!
        right
        let M'_m : Graph := (M m).induce U_mᶜ
        have hM'pos : 0 < M'_m.card := by
          obtain ⟨u, hu⟩ : ∃ u, u ∉ U_m := by
            by_contra hall; push Not at hall; exact hUm_univ (Set.eq_univ_iff_forall.mpr hall)
          have u' : Fin M'_m.card :=
            (SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ).symm ⟨u, hu⟩
          exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h u'))
        let eMod := SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule (M m) hUm_mod
        rcases hU_eq_ind with ⟨e1⟩
        rcases hZU_eq_Mm with ⟨e2⟩
        rcases hUc_eq_par with ⟨e3⟩
        rcases hZc_eq with ⟨e4⟩
        exact ⟨m, M'_m, _, hM'pos,
          ⟨eMod.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl M'_m)
              (e1.trans e2).symm (fun _ ↦ Iff.rfl))⟩,
          ⟨e3.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl B₁) e4)⟩⟩
    rcases prime_ne_bot_cases hn P hPne hP with ⟨rfl, rfl⟩ | hn4
    · -- `n = 2, P = ⊤`: `Z ≃ tensGraph (M 0) (M 1)`!
      let eTop := SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso M
      let eT := SimpleGraph.FinVertexLabeledGraph.tensIso (M 0) (M 1)
      let U₀ : Set (Fin (M 0).card) := {u | eTop.symm (eT.symm (.inl u)) ∈ U_Z}
      let U₁ : Set (Fin (M 1).card) := {w | eTop.symm (eT.symm (.inr w)) ∈ U_Z}
      by_cases hU0ne : U₀.Nonempty
      · by_cases hU1ne : U₁.Nonempty
        · -- Straddles BOTH `M 0` and `M 1` → Case 4!
          right; right; right
          have hAll0 : ∀ u ∈ U₀ᶜ, ∀ x ∈ U₀, (M 0).graph.Adj u x := by
            intro u hu x hx
            rcases hU1ne with ⟨y, hy⟩
            have hadjT : (tensGraph (M 0) (M 1)).graph.Adj (eT.symm (.inl u)) (eT.symm (.inr y))
              := by
              rw [eT.symm.map_adj_iff]; trivial
            have hadjZ : Z.graph.Adj (eTop.symm (eT.symm (.inl u))) (eTop.symm (eT.symm (.inr y)))
              :=
              (eTop.symm.map_adj_iff).mpr hadjT
            have hadjX := (hUZ_mod hu hy hx).mp hadjZ
            have hT' := (eTop.symm.map_adj_iff).mp hadjX
            have h' := (eT.symm.map_adj_iff).mp hT'
            exact h'
          have hAll1 : ∀ w ∈ U₁ᶜ, ∀ y ∈ U₁, (M 1).graph.Adj w y := by
            intro w hw y hy
            rcases hU0ne with ⟨x, hx⟩
            have hadjT : (tensGraph (M 0) (M 1)).graph.Adj (eT.symm (.inr w)) (eT.symm (.inl x))
              := by
              rw [eT.symm.map_adj_iff]; trivial
            have hadjZ : Z.graph.Adj (eTop.symm (eT.symm (.inr w))) (eTop.symm (eT.symm (.inl x)))
              :=
              (eTop.symm.map_adj_iff).mpr hadjT
            have hadjY := (hUZ_mod hw hx hy).mp hadjZ
            have hT' := (eTop.symm.map_adj_iff).mp hadjY
            have h' := (eT.symm.map_adj_iff).mp hT'
            exact h'
          let M₀'' : Graph := (M 0).induce U₀ᶜ
          let M₀' : Graph := (M 0).induce U₀
          let M₁'' : Graph := (M 1).induce U₁ᶜ
          let M₁' : Graph := (M 1).induce U₁
          have eM0 : GraphIso (M 0) (tensGraph M₀'' M₀') :=
            (isoTensOfAllCrossEdges (M 0) U₀ᶜ (fun u hu x hx ↦ hAll0 u hu x (by
              simpa only [Set.mem_compl_iff, not_not] using hx))).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                (SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (fun _ ↦ not_not)))
          have eM1 : GraphIso (M 1) (tensGraph M₁'' M₁') :=
            (isoTensOfAllCrossEdges (M 1) U₁ᶜ (fun w hw y hy ↦ hAll1 w hw y (by
              simpa only [Set.mem_compl_iff, not_not] using hy))).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                (SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (fun _ ↦ not_not)))
          have hSetU : {v | eTop.symm v ∈ U_Z} = {v | (eT v).elim (· ∈ U₀) (· ∈ U₁)} := by
            ext v
            change eTop.symm v ∈ U_Z ↔ (eT v).elim (· ∈ U₀) (· ∈ U₁)
            rcases h : eT v with x | y
            · have hEq : eT.symm (.inl x) = v := by rw [← h, eT.symm_apply_apply]
              change eTop.symm v ∈ U_Z ↔ eTop.symm (eT.symm (.inl x)) ∈ U_Z; rw [hEq]
            · have hEq : eT.symm (.inr y) = v := by rw [← h, eT.symm_apply_apply]
              change eTop.symm v ∈ U_Z ↔ eTop.symm (eT.symm (.inr y)) ∈ U_Z; rw [hEq]
          have hSetUc : {v | eTop.symm v ∈ U_Zᶜ} = {v | (eT v).elim (· ∈ U₀ᶜ) (· ∈ U₁ᶜ)} := by
            ext v
            change eTop.symm v ∉ U_Z ↔ (eT v).elim (· ∈ U₀ᶜ) (· ∈ U₁ᶜ)
            rcases h : eT v with x | y
            · have hEq : eT.symm (.inl x) = v := by rw [← h, eT.symm_apply_apply]
              change eTop.symm v ∉ U_Z ↔ eTop.symm (eT.symm (.inl x)) ∉ U_Z; rw [hEq]
            · have hEq : eT.symm (.inr y) = v := by rw [← h, eT.symm_apply_apply]
              change eTop.symm v ∉ U_Z ↔ eTop.symm (eT.symm (.inr y)) ∉ U_Z; rw [hEq]
          have eZU_tens : GraphIso (Z.induce U_Z) (tensGraph M₀' M₁') :=
            (induce_iso_of_iso eTop U_Z).trans
              ((SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                (fun v ↦ by change eTop.symm v ∈ U_Z ↔ v ∈ _; rw [← hSetU]; rfl)).trans
                (tens_induce_split_iso (M 0) (M 1) U₀ U₁))
          have eZUc_tens : GraphIso (Z.induce U_Zᶜ) (tensGraph M₀'' M₁'') :=
            (induce_iso_of_iso eTop U_Zᶜ).trans
              ((SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                (fun v ↦ by change eTop.symm v ∈ U_Zᶜ ↔ v ∈ _; rw [← hSetUc]; rfl)).trans
                (tens_induce_split_iso (M 0) (M 1) U₀ᶜ U₁ᶜ))
          have hRestPos : 0 < (tensGraph M₀'' M₁'').card := by
            rcases hNotFullZ with ⟨z, hz⟩
            have z' : Fin (Z.induce U_Zᶜ).card :=
              (SimpleGraph.FinVertexLabeledGraph.induceIso Z U_Zᶜ).symm ⟨z, hz⟩
            have w' : Fin (tensGraph M₀'' M₁'').card := eZUc_tens z'
            exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h w'))
          rcases hU_eq_ind with ⟨e1⟩
          rcases hUc_eq_par with ⟨e3⟩
          exact ⟨rfl, rfl, M₀'', M₀', M₁'', M₁', ⟨eM0⟩, ⟨eM1⟩, ⟨e1.trans eZU_tens⟩, hRestPos,
            ⟨e3.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl B₁) eZUc_tens)⟩⟩
        · -- `U₁ = ∅`, so `U_Z ⊆ fiber 0`!
          have hSub0 : ∀ z ∈ U_Z,
            (SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin 2)) M z).1 = 0 := by
            intro z hz
            rcases hc : SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin 2)) M z
              with ⟨i, u⟩
            fin_cases i
            · rfl
            · exfalso
              apply hU1ne
              refine ⟨u, ?_⟩
              change eTop.symm (eT.symm (.inr u)) ∈ U_Z
              have hEq : eTop.symm (eT.symm (.inr u)) = z := by
                have h1 : eT (eTop z) = Sum.inr u := by
                  change eT ((SimpleGraph.FinVertexLabeledGraph.tensIso (M 0) (M 1)).symm _) =
                    Sum.inr u
                  rw [eT.apply_symm_apply, RelIso.coe_fn_toEquiv, RelIso.coe_fn_toEquiv, hc]; rfl
                rw [← h1, eT.symm_apply_apply, eTop.symm_apply_apply]
              rwa [hEq]
          rcases hInFiber ⟨0, hSub0⟩ with hEq | hSub
          · exact Or.inr (Or.inl hEq)
          · exact Or.inr (Or.inr (Or.inl hSub))
      · -- `U₀ = ∅`, so `U_Z ⊆ fiber 1`!
        have hSub1 : ∀ z ∈ U_Z,
          (SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin 2)) M z).1 = 1 := by
          intro z hz
          rcases hc : SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin 2)) M z
            with ⟨i, u⟩
          fin_cases i
          · exfalso
            apply hU0ne
            refine ⟨u, ?_⟩
            change eTop.symm (eT.symm (.inl u)) ∈ U_Z
            have hEq : eTop.symm (eT.symm (.inl u)) = z := by
              have h1 : eT (eTop z) = Sum.inl u := by
                change eT ((SimpleGraph.FinVertexLabeledGraph.tensIso (M 0) (M 1)).symm _) =
                  Sum.inl u
                rw [eT.apply_symm_apply, RelIso.coe_fn_toEquiv, RelIso.coe_fn_toEquiv, hc]; rfl
              rw [← h1, eT.symm_apply_apply, eTop.symm_apply_apply]
            rwa [hEq]
          · rfl
        rcases hInFiber ⟨1, hSub1⟩ with hEq | hSub
        · exact Or.inr (Or.inl hEq)
        · exact Or.inr (Or.inr (Or.inl hSub))
    · -- `4 ≤ n`: by `proper_module_subset_fiber`, `U_Z` is contained in a single fiber!
      rcases hInFiber (proper_module_subset_fiber hn4 P hP M hM U_Z hUZ_mod hUZ_ne hUZ_prop) with
        hEq | hSub
      · exact Or.inr (Or.inl hEq)
      · exact Or.inr (Or.inr (Or.inl hSub))
  · -- `U_Z = ∅`, so `U ⊆ B₁` → Case 1!
    left
    have hU_sub_B : ∀ v ∈ U, ∃ b : Fin B₁.card, ePar v = .inl b := by
      intro v hv
      rcases hv' : ePar v with b | z
      · exact ⟨b, rfl⟩
      · exfalso; apply hUZ_ne; refine ⟨z, ?_⟩
        change ePar.symm (.inr z) ∈ U
        rwa [← hv', ePar.symm_apply_apply]
    let U_B : Set (Fin B₁.card) := {b | ePar.symm (.inl b) ∈ U}
    have hUB_mod : IsModule B₁ U_B := by
      intro b hb x y hx hy
      have h1 := hUmod hb hx hy
      rw [ePar.symm.map_adj_iff, ePar.symm.map_adj_iff] at h1
      exact h1
    have hU_eq_B : GraphEquiv ((parGraph B₁ Z).induce U) (B₁.induce U_B) := by
      let eI1 := SimpleGraph.FinVertexLabeledGraph.induceIso (parGraph B₁ Z) U
      let eI2 := SimpleGraph.FinVertexLabeledGraph.induceIso B₁ U_B
      let f : {v : Fin (parGraph B₁ Z).card // v ∈ U} → {b : Fin B₁.card // b ∈ U_B} := fun v ↦
        match h : ePar v.1 with
        | .inl b => ⟨b, by change ePar.symm (.inl b) ∈ U; rw [← h,
          ePar.symm_apply_apply]; exact v.2⟩
        | .inr z => absurd (by rcases hU_sub_B v.1 v.2 with ⟨b, hb⟩; rw [h] at hb; cases hb)
            False.elim
      let g : {b : Fin B₁.card // b ∈ U_B} → {v : Fin (parGraph B₁ Z).card // v ∈ U} := fun b ↦
        ⟨ePar.symm (.inl b.1), b.2⟩
      have hf_eq : ∀ v : {v // v ∈ U}, ePar.symm (.inl (f v).1) = v.1 := by
        intro v; dsimp only [f]
        split
        · rename_i b hb; rw [← hb, ePar.symm_apply_apply]
        · rename_i z hz; rcases hU_sub_B v.1 v.2 with ⟨b, hb⟩; rw [hz] at hb; cases hb
      have hL : Function.LeftInverse g f := fun v ↦ Subtype.ext (hf_eq v)
      have hR : Function.RightInverse g f := fun b ↦ by
        apply Subtype.ext; dsimp only [g, f]
        split
        · rename_i b' hb'; rw [ePar.apply_symm_apply] at hb'; exact (Sum.inl.inj hb').symm
        · rename_i z hz; rw [ePar.apply_symm_apply] at hz; cases hz
      exact ⟨eI1.trans ((SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
        (fun {u v} ↦ by
          change B₁.graph.Adj (f u).1 (f v).1 ↔ (parGraph B₁ Z).graph.Adj u.1 v.1
          rw [← hf_eq u, ← hf_eq v, ePar.symm.map_adj_iff]; rfl)
        (fun u ↦ by
          change B₁.label (f u).1 = (parGraph B₁ Z).label u.1
          have hl : (parGraph B₁ Z).label u.1 =
              (B₁.toLabeledGraph.par Z.toLabeledGraph).label (ePar u.1) := (ePar.map_label u.1).symm
          rw [hl, ← hf_eq u, ePar.apply_symm_apply]; rfl)).trans eI2.symm)⟩
    have hUc_eq_par : GraphEquiv ((parGraph B₁ Z).induce Uᶜ) (parGraph (B₁.induce U_Bᶜ) Z) := by
      have hSet : Uᶜ = {v | (ePar v).elim (· ∈ U_Bᶜ) (fun _ ↦ True)} := by
        ext v
        change v ∉ U ↔ (ePar v).elim (· ∈ U_Bᶜ) (fun _ ↦ True)
        rcases hv : ePar v with b | z
        · have hEq : ePar.symm (.inl b) = v := by rw [← hv, ePar.symm_apply_apply]
          change v ∉ U ↔ ePar.symm (.inl b) ∉ U
          rw [hEq]
        · simp only [Sum.elim_inr, iff_true]
          intro hvU; rcases hU_sub_B v hvU with ⟨b, hb⟩; rw [hv] at hb; cases hb
      exact ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
        (fun v ↦ by change v ∈ Uᶜ ↔ v ∈ _; rw [hSet])).trans
        (par_induce_left_iso B₁ Z U_Bᶜ)⟩
    let eMod := SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule B₁ hUB_mod
    rcases hU_eq_B with ⟨e1⟩
    exact ⟨B₁.induce U_Bᶜ, _,
      ⟨eMod.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) e1.symm (fun _ ↦ Iff.rfl))⟩,
      hUc_eq_par⟩

/-- Classifies Case 2 of `plug_eq_par_connected_classify` for `Z = skeletonCompose P M`:
if `Z ≃ C'[B₀]_{R'}` and `H' ≃ G ⅋ C'[A₀]_{R'}` for a rule `r ∈ GS`, then either the rule acts
strictly inside some module `M i` (Case (a2)), or `C' = ∅` and `r = pdr` with all `N_j = ∅`
(Case (d) with empty `N`). -/
theorem prime_inside_step_classify {H' G C' A₀ B₀ : Graph} {R' : Set (Fin C'.card)}
    {r : Rule} (hr : r ∈ GS) (hab : r A₀ B₀)
    {n : ℕ} {P : SimpleGraph (Fin n)} {M : Fin n → Graph}
    (hn : 2 ≤ n) (hPne : P ≠ ⊥) (hP : P.IsPrimeGraph) (hM : ∀ i, 0 < (M i).card)
    (eZ : GraphIso (skeletonCompose P M) (contextPlug C' R' B₀))
    (eH' : GraphIso H' (parGraph G (contextPlug C' R' A₀))) :
    (∃ (i : Fin n) (M' : Graph),
      SeqStep GS M' (M i) ∧
      GraphEquiv H' (parGraph G (skeletonCompose P (Function.update M i M')))) ∨
    (∃ (G' : Graph) (N : Fin n → Graph),
      GraphEquiv G (parGraph G' (skeletonCompose Pᶜ N)) ∧
      GraphEquiv H' (parGraph G' (bigTensGraph fun i ↦ parGraph (N i) (M i)))) := by
  classical
  have hB0card : 2 ≤ B₀.card := gs_rule_two_le_card hr hab
  have hB0pos : 0 < B₀.card := by omega
  let Z := skeletonCompose P M
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C' R' B₀
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P M
  let U_B : Set (Fin Z.card) := {v | ∃ b : Fin B₀.card, ePlug (eZ v) = .inr b}
  have hUB_ne : U_B.Nonempty := by
    refine ⟨eZ.symm (ePlug.symm (.inr ⟨0, hB0pos⟩)), ⟨0, hB0pos⟩, ?_⟩
    rw [eZ.apply_symm_apply, ePlug.apply_symm_apply]
  have hUB_mod : IsModule Z U_B := by
    rintro w hw x y ⟨bx, hbx⟩ ⟨by_, hby⟩
    rcases hw' : ePlug (eZ w) with c | bw
    · rw [← eZ.map_adj_iff, ← ePlug.map_adj_iff, hw', hbx,
        ← eZ.map_adj_iff, ← ePlug.map_adj_iff, hw', hby]
      simp only [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
    · exact absurd ⟨bw, hw'⟩ hw
  by_cases hFull : U_B = Set.univ
  · -- `C'.card = 0`, so `Z ≃ B₀`! Only `pdr` with `Q(N) = ∅` is connected!
    right
    have hC'0 : C'.card = 0 := by
      by_contra hne
      let v := eZ.symm (ePlug.symm (.inl ⟨0, Nat.pos_of_ne_zero hne⟩))
      have hv : v ∈ U_B := hFull ▸ Set.mem_univ v
      rcases hv with ⟨b, hb⟩
      rw [eZ.apply_symm_apply, ePlug.apply_symm_apply] at hb; cases hb
    have eC'0 : GraphIso C' unitGraph := isoEmptyOfCardZero hC'0
    have eZB0 : GraphIso Z B₀ :=
      eZ.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eC'0
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl B₀) (fun v ↦
          False.elim (Fin.elim0 (finCongr hC'0 v)))).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph B₀).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar B₀)))
    have eH'A0 : GraphIso H' (parGraph G A₀) :=
      eH'.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl G)
        ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eC'0
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl A₀) (fun v ↦
            False.elim (Fin.elim0 (finCongr hC'0 v)))).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph A₀).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar A₀))))
    have hZconn : Z.graph.Connected := prime_compose_connected hn P hPne hP M hM
    have hB0conn : B₀.graph.Connected := eZB0.toSimpleGraphIso.connected_iff.mp hZconn
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · rcases hab with ⟨b, rfl, rfl⟩
      have h1 : 0 < (atomGraph (atomDual b)).card := Nat.zero_lt_one
      have h2 : 0 < (atomGraph b).card := Nat.zero_lt_one
      exact absurd hB0conn (SimpleGraph.FinVertexLabeledGraph.par_not_connected h1 h2)
    · rcases hab with ⟨B, S, A, hS, hA, rfl, rfl⟩
      have hBpos : 0 < B.card := by
        rcases hS with ⟨s, _⟩; exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h s))
      exact absurd hB0conn (SimpleGraph.FinVertexLabeledGraph.par_not_connected hBpos hA)
    · rcases hab with ⟨k, Q, A, N, hk4, hQ, hApos, rfl, rfl⟩
      have hQc : Qᶜ.IsPrimeGraph := SimpleGraph.isPrimeGraph_compl.mpr hQ
      have hQApos : 0 < (skeletonCompose Qᶜ A).card := by
        change 0 < ∑ j : Fin k, (A j).card
        exact Finset.sum_pos (fun j _ ↦ hApos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hQN0 : (skeletonCompose Q N).card = 0 := by
        by_contra hne
        exact SimpleGraph.FinVertexLabeledGraph.par_not_connected hQApos
          (Nat.pos_of_ne_zero hne) hB0conn
      have hN0 : ∀ j : Fin k, (N j).card = 0 := by
        intro j
        have hsum : ∑ i : Fin k, (N i).card = 0 := hQN0
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans (le_of_eq hsum))
      have eZ_QA : GraphIso Z (skeletonCompose Qᶜ A) :=
        eZB0.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (isoEmptyOfCardZero hQN0)).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _))
      rcases prime_ne_bot_cases hn P hPne hP with ⟨rfl, rfl⟩ | hn4
      · exfalso
        have eTens : GraphIso (tensGraph (M 0) (M 1)) (skeletonCompose Qᶜ A) :=
          (SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso M).symm.trans eZ_QA
        exact (SimpleGraph.FinVertexLabeledGraph.not_tens_iso_prime_compose
          (hM 0) (hM 1) hk4 hQc hApos).false eTens
      · obtain ⟨_, hUniq⟩ := SimpleGraph.FinVertexLabeledGraph.unique_prime_compose_iso
          hn hP hM (SimpleGraph.FinVertexLabeledGraph.Iso.refl Z) (by omega) hQc hApos eZ_QA
        obtain ⟨σ, hσ⟩ := hUniq hn4
        have hEmpPc : (skeletonCompose Pᶜ (fun _ : Fin n ↦ unitGraph)).card = 0 := by
          change ∑ _ : Fin n, 0 = 0; simp
        have eG_par : GraphIso G (parGraph G (skeletonCompose Pᶜ (fun _ : Fin n ↦ unitGraph))) :=
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty G).symm.trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl G) (isoEmptyOfCardZero hEmpPc).symm)
        have hBT : GraphEquiv (bigTensGraph fun j ↦ parGraph (A j) (N j))
            (bigTensGraph fun i ↦ parGraph unitGraph (M i)) := by
          refine bigTensGraph_equiv_of_equiv σ.toEquiv.symm _ _ (fun j ↦ ?_)
          have hMi : GraphIso (M (σ.symm j)) (A j) := by
            have := Classical.choice (hσ (σ.symm j)); rwa [σ.apply_symm_apply] at this
          have eAjNj : GraphIso (parGraph (A j) (N j)) (A j) :=
            (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl (A j))
              (isoEmptyOfCardZero (hN0 j))).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty (A j))
          exact ⟨eAjNj.trans (hMi.symm.trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar _).symm)⟩
        rcases hBT with ⟨eBT⟩
        exact ⟨G, fun _ ↦ unitGraph, ⟨eG_par⟩,
          ⟨eH'A0.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl G) eBT)⟩⟩
  · -- `U_B` is a nonempty proper module of `Z = P(M)`: must lie inside a single fiber `m`!
    left
    have hInFib : ∃ m : Fin n, ∀ v ∈ U_B, (eC v).1 = m := by
      rcases prime_ne_bot_cases hn P hPne hP with ⟨rfl, rfl⟩ | hn4
      · -- For `n = 2, P = ⊤`, `U_B` cannot meet both `M 0` and `M 1` by `gs_rule_not_tens`!
        let eTop := SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso M
        let eT := SimpleGraph.FinVertexLabeledGraph.tensIso (M 0) (M 1)
        let U₀ : Set (Fin (M 0).card) := {u | eTop.symm (eT.symm (.inl u)) ∈ U_B}
        let U₁ : Set (Fin (M 1).card) := {w | eTop.symm (eT.symm (.inr w)) ∈ U_B}
        by_cases h0 : U₀.Nonempty
        · by_cases h1 : U₁.Nonempty
          · exfalso
            have hSet : {v | eTop.symm v ∈ U_B} = {v | (eT v).elim (· ∈ U₀) (· ∈ U₁)} := by
              ext v
              change eTop.symm v ∈ U_B ↔ (eT v).elim (· ∈ U₀) (· ∈ U₁)
              rcases hv : eT v with x | y
              · have hEq : eT.symm (.inl x) = v := by rw [← hv, eT.symm_apply_apply]
                change eTop.symm v ∈ U_B ↔ eTop.symm (eT.symm (.inl x)) ∈ U_B; rw [hEq]
              · have hEq : eT.symm (.inr y) = v := by rw [← hv, eT.symm_apply_apply]
                change eTop.symm v ∈ U_B ↔ eTop.symm (eT.symm (.inr y)) ∈ U_B; rw [hEq]
            have eB0_ind : GraphIso B₀ (Z.induce U_B) := by
              let eI := SimpleGraph.FinVertexLabeledGraph.induceIso Z U_B
              let f : Fin B₀.card → {v : Fin Z.card // v ∈ U_B} := fun b ↦
                ⟨eZ.symm (ePlug.symm (.inr b)), b, by rw [eZ.apply_symm_apply,
                  ePlug.apply_symm_apply]⟩
              let g : {v : Fin Z.card // v ∈ U_B} → Fin B₀.card := fun v ↦
                match h : ePlug (eZ v.1) with
                | .inl c => absurd (by rcases v.2 with ⟨b, hb⟩; rw [h] at hb; cases hb) False.elim
                | .inr b => b
              have hL : Function.LeftInverse g f := fun b ↦ by
                dsimp only [f, g]
                split
                · rename_i c hc; rw [eZ.apply_symm_apply, ePlug.apply_symm_apply] at hc; cases hc
                · rename_i b' hb'; rw [eZ.apply_symm_apply, ePlug.apply_symm_apply] at hb'
                  exact (Sum.inr.inj hb').symm
              have hR : Function.RightInverse g f := fun v ↦ by
                apply Subtype.ext; dsimp only [g, f]
                split
                · rename_i c hc; rcases v.2 with ⟨b, hb⟩; rw [hc] at hb; cases hb
                · rename_i b hb; rw [← hb, ePlug.symm_apply_apply, eZ.symm_apply_apply]
              exact (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
                (fun {b₁ b₂} ↦ by
                  change Z.graph.Adj (eZ.symm (ePlug.symm (.inr b₁)))
                    (eZ.symm (ePlug.symm (.inr b₂))) ↔ B₀.graph.Adj b₁ b₂
                  rw [eZ.symm.map_adj_iff, ePlug.symm.map_adj_iff]; rfl)
                (fun b ↦ by
                  change Z.label (eZ.symm (ePlug.symm (.inr b))) = B₀.label b
                  have h2 : (contextPlug C' R' B₀).label (ePlug.symm (.inr b)) = B₀.label b :=
                    ePlug.symm.map_label (.inr b)
                  rw [graphIso_map_label eZ.symm, h2])).trans eI.symm
            have eB0_tens : GraphIso B₀ (tensGraph ((M 0).induce U₀) ((M 1).induce U₁)) :=
              eB0_ind.trans ((induce_iso_of_iso eTop U_B).trans
                ((SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                  (fun v ↦ by change eTop.symm v ∈ U_B ↔ v ∈ _; rw [← hSet]; rfl)).trans
                  (tens_induce_split_iso (M 0) (M 1) U₀ U₁)))
            have hPos0 : 0 < ((M 0).induce U₀).card := by
              rcases h0 with ⟨u, hu⟩
              have u' := (SimpleGraph.FinVertexLabeledGraph.induceIso (M 0) U₀).symm ⟨u, hu⟩
              exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h u'))
            have hPos1 : 0 < ((M 1).induce U₁).card := by
              rcases h1 with ⟨w, hw⟩
              have w' := (SimpleGraph.FinVertexLabeledGraph.induceIso (M 1) U₁).symm ⟨w, hw⟩
              exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h w'))
            exact (gs_rule_not_tens hr hab hPos0 hPos1).false eB0_tens
          · refine ⟨0, fun v hv ↦ ?_⟩
            rcases hc : eC v with ⟨i, u⟩
            fin_cases i
            · rfl
            · exfalso; apply h1; refine ⟨u, ?_⟩
              change eTop.symm (eT.symm (.inr u)) ∈ U_B
              have hEq : eTop.symm (eT.symm (.inr u)) = v := by
                have h2 : eT (eTop v) = Sum.inr u := by
                  change eT ((SimpleGraph.FinVertexLabeledGraph.tensIso (M 0) (M 1)).symm _) =
                    Sum.inr u
                  rw [eT.apply_symm_apply, RelIso.coe_fn_toEquiv, RelIso.coe_fn_toEquiv]
                  have hc' : SimpleGraph.FinVertexLabeledGraph.composeIso
                      (⊤ : SimpleGraph (Fin 2)) M v = ⟨1, u⟩ := hc
                  rw [hc']; rfl
                rw [← h2, eT.symm_apply_apply, eTop.symm_apply_apply]
              rwa [hEq]
        · refine ⟨1, fun v hv ↦ ?_⟩
          rcases hc : eC v with ⟨i, u⟩
          fin_cases i
          · exfalso; apply h0; refine ⟨u, ?_⟩
            change eTop.symm (eT.symm (.inl u)) ∈ U_B
            have hEq : eTop.symm (eT.symm (.inl u)) = v := by
              have h2 : eT (eTop v) = Sum.inl u := by
                change eT ((SimpleGraph.FinVertexLabeledGraph.tensIso (M 0) (M 1)).symm _) =
                  Sum.inl u
                rw [eT.apply_symm_apply, RelIso.coe_fn_toEquiv, RelIso.coe_fn_toEquiv]
                have hc' : SimpleGraph.FinVertexLabeledGraph.composeIso
                    (⊤ : SimpleGraph (Fin 2)) M v = ⟨0, u⟩ := hc
                rw [hc']; rfl
              rw [← h2, eT.symm_apply_apply, eTop.symm_apply_apply]
            rwa [hEq]
          · rfl
      · exact proper_module_subset_fiber hn4 P hP M hM U_B hUB_mod hUB_ne hFull
    rcases hInFib with ⟨m, hm⟩
    -- Use `plugIsoOfHolePreserving` on `Z ≃ contextPlug C' R' B₀` vs `C₁[M_m'][B₀]`!
    let U_m : Set (Fin (M m).card) := {u | eC.symm ⟨m, u⟩ ∈ U_B}
    have hUm_mod : IsModule (M m) U_m := by
      intro u hu x y hx hy
      have h1 := hUB_mod hu hx hy
      rw [eC.symm.map_adj_iff, eC.symm.map_adj_iff] at h1
      simpa [SimpleGraph.LabeledGraph.compose_adj] using h1
    let M_m' : Graph := (M m).induce U_mᶜ
    let ePlugMod := SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule (M m) hUm_mod
    let S_m' : Set (Fin M_m'.card) :=
      {u | ∀ x ∈ U_m, (M m).graph.Adj
        ((SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ u).1) x}
    let eIndB := SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_m
    have hToFib : ∀ b : Fin B₀.card, ∃ u : Fin (M m).card, eC (eZ.symm (ePlug.symm (.inr b))) =
      ⟨m, u⟩ := by
      intro b
      have hv : eZ.symm (ePlug.symm (.inr b)) ∈ U_B :=
        ⟨b, by rw [eZ.apply_symm_apply, ePlug.apply_symm_apply]⟩
      have hi := hm _ hv
      rcases h : eC (eZ.symm (ePlug.symm (.inr b))) with ⟨i, u⟩
      rw [h] at hi; dsimp only at hi; subst hi; exact ⟨u, rfl⟩
    let fB : Fin B₀.card → {u : Fin (M m).card // u ∈ U_m} := fun b ↦
      ⟨Classical.choose (hToFib b), by
        have hu := Classical.choose_spec (hToFib b)
        change eC.symm ⟨m, _⟩ ∈ U_B
        rw [← hu, eC.symm_apply_apply]
        exact ⟨b, by rw [eZ.apply_symm_apply, ePlug.apply_symm_apply]⟩⟩
    let gB : {u : Fin (M m).card // u ∈ U_m} → Fin B₀.card := fun u ↦
      match h : ePlug (eZ (eC.symm ⟨m, u.1⟩)) with
      | .inl c => absurd (by rcases u.2 with ⟨b, hb⟩; rw [h] at hb; cases hb) False.elim
      | .inr b => b
    have hfB_eq : ∀ b : Fin B₀.card, eC.symm ⟨m, (fB b).1⟩ = eZ.symm (ePlug.symm (.inr b)) := by
      intro b; rw [← Classical.choose_spec (hToFib b), eC.symm_apply_apply]
    have hLeftB : Function.LeftInverse gB fB := fun b ↦ by
      dsimp only [gB]
      split
      · rename_i c hc; rw [hfB_eq b, eZ.apply_symm_apply, ePlug.apply_symm_apply] at hc; cases hc
      · rename_i b' hb'; rw [hfB_eq b, eZ.apply_symm_apply, ePlug.apply_symm_apply] at hb'
        exact (Sum.inr.inj hb').symm
    have hRightB : Function.RightInverse gB fB := fun u ↦ by
      apply Subtype.ext; dsimp only [gB]
      split
      · rename_i c hc; rcases u.2 with ⟨b, hb⟩; rw [hc] at hb; cases hb
      · rename_i b hb
        have h1 := hfB_eq b
        have h2 : eZ.symm (ePlug.symm (.inr b)) = eC.symm ⟨m, u.1⟩ := by
          rw [← hb, ePlug.symm_apply_apply, eZ.symm_apply_apply]
        rw [h2] at h1
        have h3 := eC.symm.injective h1
        exact eq_of_heq (Sigma.mk.inj_iff.mp h3).2
    let eIndB_B0 : GraphIso ((M m).induce U_m) B₀ :=
      eIndB.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fB, gB, hLeftB, hRightB⟩
        (fun {b₁ b₂} ↦ by
          change (M m).graph.Adj (fB b₁).1 (fB b₂).1 ↔ B₀.graph.Adj b₁ b₂
          have hStep : (M m).graph.Adj (fB b₁).1 (fB b₂).1 ↔
              Z.graph.Adj (eC.symm ⟨m, (fB b₁).1⟩) (eC.symm ⟨m, (fB b₂).1⟩) := by
            rw [eC.symm.map_adj_iff]; simp
          rw [hStep, hfB_eq b₁, hfB_eq b₂, eZ.symm.map_adj_iff, ePlug.symm.map_adj_iff]; rfl)
        (fun b ↦ by
          change (M m).label (fB b).1 = B₀.label b
          have h1 : (M m).label (fB b).1 = Z.label (eC.symm ⟨m, (fB b).1⟩) :=
            (eC.symm.map_label ⟨m, (fB b).1⟩).symm
          have h2 : (contextPlug C' R' B₀).label (ePlug.symm (.inr b)) = B₀.label b :=
            ePlug.symm.map_label (.inr b)
          rw [h1, hfB_eq b, graphIso_map_label eZ.symm, h2])).symm
    let eMm : GraphIso (M m) (contextPlug M_m' S_m' B₀) :=
      SimpleGraph.LabeledGraph.Iso.trans ePlugMod
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl M_m') eIndB_B0 (fun _ ↦ Iff.rfl))
    -- Now invoke `plugIsoOfHolePreserving`!
    let C₁ : Graph := skeletonCompose P (Function.update M m unitGraph)
    let R₁ : Set (Fin C₁.card) :=
      {v : Fin (skeletonCompose P (Function.update M m unitGraph)).card |
        P.Adj (finSigmaFinEquiv.symm v).1 m}
    let eCompPlug (X : Graph) :=
      SimpleGraph.LabeledGraph.Iso.trans
        (composeUpdateAsPlugIso P M m (contextPlug M_m' S_m' X))
        (plugAssocIso C₁ M_m' R₁ S_m' X)
    let eFam : ∀ j : Fin n, GraphIso (M j)
        (Function.update M m (contextPlug M_m' S_m' B₀) j) := fun j ↦
      if hj : j = m then
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hj])).trans
          (eMm.trans (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp [hj])))
      else
        SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp [hj])
    let eStep1 : GraphIso Z (skeletonCompose P (Function.update M m (contextPlug M_m' S_m' B₀))) :=
      SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := P)) eFam
    let eAll := eZ.symm.trans (eStep1.trans (eCompPlug B₀))
    have hpres : ∀ v : Fin (contextPlug C' R' B₀).card,
        (∃ b : Fin B₀.card, ePlug v = .inr b) ↔
        (∃ b' : Fin B₀.card,
          SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀ (eAll v) =
            .inr b') := by
      intro v
      have h1 : (∃ b : Fin B₀.card, ePlug v = .inr b) ↔ eZ.symm v ∈ U_B := by
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b, by rw [eZ.apply_symm_apply]; exact hb⟩
        · rintro ⟨b, hb⟩; rw [eZ.apply_symm_apply] at hb; exact ⟨b, hb⟩
      set w := eZ.symm v
      have h2 : (∃ b' : Fin B₀.card,
          SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀
            (eCompPlug B₀ (eStep1 w)) = .inr b') ↔ w ∈ U_B := by
        let eMX := SimpleGraph.FinVertexLabeledGraph.composeIso P
          (Function.update M m (contextPlug M_m' S_m' B₀))
        let eP0 := SimpleGraph.FinVertexLabeledGraph.plugIso M_m' S_m' B₀
        have hPlugAssocInr : ∀ z : Fin (contextPlug C₁ R₁ (contextPlug M_m' S_m' B₀)).card,
            (∃ b' : Fin B₀.card,
              SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀
                (plugAssocIso C₁ M_m' R₁ S_m' B₀ z) = .inr b') ↔
            (∃ (x : Fin (contextPlug M_m' S_m' B₀).card) (b' : Fin B₀.card),
              SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M_m' S_m' B₀) z =
                .inr x ∧
              eP0 x = .inr b') := by
          intro z
          have hval : SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀
              (plugAssocIso C₁ M_m' R₁ S_m' B₀ z) =
              Sum.map (SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ M_m').symm id
                ((Equiv.sumAssoc (Fin C₁.card) (Fin M_m'.card) (Fin B₀.card)).symm
                  (Sum.map id eP0
                    (SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁
                      (contextPlug M_m' S_m' B₀) z))) := by
            change (SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀)
              ((SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀).symm _) =
              _
            rw [(SimpleGraph.FinVertexLabeledGraph.plugIso
              (contextPlug C₁ R₁ M_m') _ B₀).apply_symm_apply]
            rfl
          rw [hval]
          rcases hz : SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁
              (contextPlug M_m' S_m' B₀) z with c | b
          · simp only [Sum.map_inl, Equiv.sumAssoc_symm_apply_inl, reduceCtorEq,
              exists_false, false_and]
          · rcases hb : eP0 b with u0 | a0
            · simp only [Sum.map_inr, hb, Equiv.sumAssoc_symm_apply_inr_inl, Sum.map_inl,
                reduceCtorEq, exists_false, false_iff, not_exists, not_and]
              rintro x y hxb hx; cases hxb; rw [hb] at hx; cases hx
            · simp only [Sum.map_inr, hb, Equiv.sumAssoc_symm_apply_inr_inr, Sum.inr.injEq,
                id_eq, exists_eq', true_iff]
              exact ⟨b, a0, rfl, hb⟩
        have hCompUpdInr : ∀ z : Fin (skeletonCompose P
            (Function.update M m (contextPlug M_m' S_m' B₀))).card,
            ∀ b : Fin (contextPlug M_m' S_m' B₀).card,
            SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M_m' S_m' B₀)
              (composeUpdateAsPlugIso P M m (contextPlug M_m' S_m' B₀) z) = .inr b ↔
            ∃ h : (eMX z).1 = m, Fin.cast (by rw [h, Function.update_self]) (eMX z).2 = b := by
          intro z b
          change (SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M_m' S_m' B₀))
            ((SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M_m' S_m' B₀)).symm _) =
            .inr b ↔ _
          rw [(SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁
            (contextPlug M_m' S_m' B₀)).apply_symm_apply]
          rcases hmz : eMX z with ⟨j, u⟩
          dsimp only
          by_cases hj : j = m
          · subst hj
            have hVal : Sum.map
                (SimpleGraph.FinVertexLabeledGraph.composeIso P
                  (Function.update M j unitGraph)).symm id
                (if h : j = j then
                  Sum.inr (Fin.cast (by rw [h, Function.update_self]) u)
                else
                  Sum.inl ⟨j, Fin.cast (by rw [Function.update_of_ne h, Function.update_of_ne h])
                    u⟩) =
                Sum.inr (Fin.cast (by rw [Function.update_self]) u) := by
              simp only [dite_true, Sum.map_inr, id_eq]
            change Sum.map
                (SimpleGraph.FinVertexLabeledGraph.composeIso P
                  (Function.update M j unitGraph)).symm id
                (if h : j = j then
                  Sum.inr (Fin.cast (by rw [h, Function.update_self]) u)
                else
                  Sum.inl ⟨j, Fin.cast (by rw [Function.update_of_ne h, Function.update_of_ne h])
                    u⟩) = .inr b ↔ _
            rw [hVal]
            simp only [Sum.inr.injEq, exists_true_left]
          · have hVal : Sum.map
                (SimpleGraph.FinVertexLabeledGraph.composeIso P
                  (Function.update M m unitGraph)).symm id
                (if h : j = m then
                  Sum.inr (Fin.cast (by rw [h, Function.update_self]) u)
                else
                  Sum.inl ⟨j, Fin.cast (by rw [Function.update_of_ne h, Function.update_of_ne h])
                    u⟩) =
                Sum.inl ((SimpleGraph.FinVertexLabeledGraph.composeIso P
                  (Function.update M m unitGraph)).symm
                    ⟨j, Fin.cast (by rw [Function.update_of_ne hj, Function.update_of_ne hj])
                      u⟩) := by
              simp only [hj, dite_false, Sum.map_inl]
            change Sum.map
                (SimpleGraph.FinVertexLabeledGraph.composeIso P
                  (Function.update M m unitGraph)).symm id
                (if h : j = m then
                  Sum.inr (Fin.cast (by rw [h, Function.update_self]) u)
                else
                  Sum.inl ⟨j, Fin.cast (by rw [Function.update_of_ne h, Function.update_of_ne h])
                    u⟩) = .inr b ↔ _
            rw [hVal]
            simp only [reduceCtorEq, false_iff, not_exists]
            exact fun h ↦ absurd h hj
        have hRHS : ∀ z : Fin (skeletonCompose P
            (Function.update M m (contextPlug M_m' S_m' B₀))).card,
            (∃ b' : Fin B₀.card,
              SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀
                (eCompPlug B₀ z) = .inr b') ↔
            (∃ (h : (eMX z).1 = m) (b' : Fin B₀.card),
              eP0 (Fin.cast (by rw [h, Function.update_self]) (eMX z).2) = .inr b') := by
          intro z
          change (∃ b' : Fin B₀.card,
            SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M_m') _ B₀
              (plugAssocIso C₁ M_m' R₁ S_m' B₀
                (composeUpdateAsPlugIso P M m (contextPlug M_m' S_m' B₀) z)) = .inr b') ↔ _
          rw [hPlugAssocInr]
          constructor
          · rintro ⟨b, b', hb, hb'⟩
            rcases (hCompUpdInr z b).mp hb with ⟨h, rfl⟩
            exact ⟨h, b', hb'⟩
          · rintro ⟨h, b', hb'⟩
            exact ⟨Fin.cast (by rw [h, Function.update_self]) (eMX z).2, b',
              (hCompUpdInr z _).mpr ⟨h, rfl⟩, hb'⟩
        rw [hRHS (eStep1 w)]
        have heS : eMX (eStep1 w) = ⟨(eC w).1, eFam (eC w).1 (eC w).2⟩ := by
          change eMX (eMX.symm _) = _
          rw [eMX.apply_symm_apply]
          rfl
        rw [heS]; dsimp only
        have hofEq_cast : ∀ {G₁ G₂ : Graph} (h : G₁ = G₂) (x : Fin G₁.card),
            Fin.cast (congrArg Graph.card h.symm)
              (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq h x) = x := by
          rintro G₁ _ rfl x; rfl
        have heMm_apply : ∀ u : Fin (M m).card,
            eP0 (eMm u) =
              if hu : u ∈ U_m then .inr (gB ⟨u, hu⟩)
              else .inl ((SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ).symm ⟨u,
                hu⟩) := by
          intro u
          have h1 : eP0 (eMm u) =
              Sum.map id eIndB_B0
                (SimpleGraph.FinVertexLabeledGraph.plugIso M_m' S_m' ((M m).induce U_m)
                  (ePlugMod u)) := by
            change eP0 (eP0.symm _) = _
            rw [eP0.apply_symm_apply]; rfl
          rw [h1]
          have h2 : SimpleGraph.FinVertexLabeledGraph.plugIso M_m' S_m' ((M m).induce U_m)
                (ePlugMod u) =
              if hu : u ∈ U_m then .inr (eIndB.symm ⟨u, hu⟩)
              else .inl ((SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ).symm ⟨u,
                hu⟩) := by
            change (SimpleGraph.FinVertexLabeledGraph.plugIso M_m' S_m' ((M m).induce U_m))
              ((SimpleGraph.FinVertexLabeledGraph.plugIso M_m' S_m' ((M m).induce U_m)).symm _) = _
            rw [(SimpleGraph.FinVertexLabeledGraph.plugIso M_m' S_m'
              ((M m).induce U_m)).apply_symm_apply]
            have hmod : ((M m).toLabeledGraph.plugIsoOfModule hUm_mod) u =
                if hu : u ∈ U_m then Sum.inr ⟨u, hu⟩ else Sum.inl ⟨u, hu⟩ := by
              apply ((M m).toLabeledGraph.plugIsoOfModule hUm_mod).symm.injective
              rw [((M m).toLabeledGraph.plugIsoOfModule hUm_mod).symm_apply_apply]
              by_cases hu : u ∈ U_m
              · simp only [hu, dite_true]; rfl
              · simp only [hu, dite_false]; rfl
            change Sum.map (SimpleGraph.FinVertexLabeledGraph.induceIso (M m) U_mᶜ).symm
              eIndB.symm (((M m).toLabeledGraph.plugIsoOfModule hUm_mod) u) = _
            rw [hmod]
            by_cases hu : u ∈ U_m
            · simp only [hu, dite_true, Sum.map_inr]
            · simp only [hu, dite_false, Sum.map_inl]
          rw [h2]
          split_ifs with hu
          · simp only [Sum.map_inr]
            congr 1
            simp only [eIndB_B0, SimpleGraph.LabeledGraph.Iso.trans_apply,
              eIndB.apply_symm_apply]; rfl
          · simp only [Sum.map_inl, id_eq]
        constructor
        · rintro ⟨hj, b', hb'⟩
          revert hj hb'
          rcases hcw : eC w with ⟨j, u⟩
          intro hj hb'; dsimp only at hj hb'; subst hj
          have heFam_eq : Fin.cast (by rw [Function.update_self]) (eFam j u) = eMm u := by
            simp only [eFam, dite_true, SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply,
              SimpleGraph.FinVertexLabeledGraph.Iso.ofEq_apply]
            exact hofEq_cast (Function.update_self j (contextPlug M_m' S_m' B₀) M).symm (eMm u)
          rw [heFam_eq, heMm_apply] at hb'
          have huMem : u ∈ U_m := by by_contra hnot; simp [hnot] at hb'
          have hweq : w = eC.symm ⟨j, u⟩ := by rw [← hcw, eC.symm_apply_apply]
          rwa [hweq]
        · intro hwU
          have hj : (eC w).1 = m := hm w hwU
          rcases hcw : eC w with ⟨j, u⟩
          rw [hcw] at hj; dsimp only at hj; subst hj
          have huMem : u ∈ U_m := by
            change eC.symm ⟨j, u⟩ ∈ U_B; rw [← hcw, eC.symm_apply_apply]; exact hwU
          refine ⟨rfl, gB ⟨u, huMem⟩, ?_⟩
          have heFam_eq : Fin.cast (by rw [Function.update_self]) (eFam j u) = eMm u := by
            simp only [eFam, dite_true, SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply,
              SimpleGraph.FinVertexLabeledGraph.Iso.ofEq_apply]
            exact hofEq_cast (Function.update_self j (contextPlug M_m' S_m' B₀) M).symm (eMm u)
          rw [heFam_eq, heMm_apply]; simp [huMem]
      exact h1.trans h2.symm
    have hUnif := plugIsoOfHolePreserving hB0pos eAll hpres
    exact ⟨m, contextPlug M_m' S_m' A₀,
      ⟨M_m', S_m', A₀, B₀, r, hr, hab, def_equiv_refl _, ⟨eMm⟩⟩,
      ⟨eH'.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl G)
        ((hUnif A₀).trans (eCompPlug A₀).symm))⟩⟩

end

end Papers.arxiv_2012_01102
