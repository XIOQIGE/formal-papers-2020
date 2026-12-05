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

public import Papers.arxiv_2012_01102.Part1_SplittingPrimeCases

/-!
# Splitting and Context Reduction for System `GS`

Proves all five splitting and context-reduction lemmas of Section 6 and Appendix A of Acclavio,
Horne, and Straßburger (2022) simultaneously by well-founded induction on `graphSize`:

- `lem_splitting_prime` (`lem:splitting:prime`)
- `lem_splitting_tens` (`lem:splitting:tens`)
- `lem_splitting_multitens` (`lem:splitting:multitens`)
- `lem_splitting_atom` (`lem:splitting:atom`)
- `lem_conred` (`lem:conred`)

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section


/-! ### 3. Prime-splitting inductive step (`splitPrime_step`) -/

private theorem splitPrime_case_bIII {sz : ℕ × ℕ}
    (hIH : ∀ sz', SizeLT sz' sz → SplitAllPred sz')
    {G C B₀ B₁ A H' : Graph} (hApos : 0 < A.card)
    {n : ℕ} (hn : 2 ≤ n) (P : SimpleGraph (Fin n)) (hPne : P ≠ ⊥) (hP : P.IsPrimeGraph)
    (M : Fin n → Graph) (hM : ∀ i, 0 < (M i).card)
    (hG : GraphEquiv G (parGraph (parGraph C B₀) (parGraph B₁ A)))
    (hlt : SizeLT (graphSize H') sz) (hpH' : Proves GS H')
    {k : ℕ} (hk : 2 ≤ k) (Q : SimpleGraph (Fin k)) (hQne : Q ≠ ⊥) (hQ : Q.IsPrimeGraph)
    (N : Fin k → Graph) (hN : ∀ j, 0 < (N j).card) (j₀ : Fin k)
    (hH' : GraphEquiv H' (parGraph (parGraph C B₀) (skeletonCompose Q N)))
    (hNj0 : GraphEquiv (N j₀) A)
    (hQrem : GraphEquiv (skeletonCompose Q (Function.update N j₀ unitGraph))
      (parGraph B₁ (skeletonCompose P M)))
    (hFib : ∀ ℓ : Fin k, ℓ ≠ j₀ →
      ∃ U_ℓ : Set (Fin (parGraph B₁ (skeletonCompose P M)).card),
        IsModule (parGraph B₁ (skeletonCompose P M)) U_ℓ ∧ U_ℓ.Nonempty ∧
        (∃ z : Fin (skeletonCompose P M).card,
          (FinVertexLabeledGraph.parIso B₁ (skeletonCompose P M)).symm (.inr z) ∉ U_ℓ) ∧
        GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce U_ℓ) (N ℓ) ∧
        GraphEquiv ((parGraph B₁ (skeletonCompose P M)).induce U_ℓᶜ)
          (skeletonCompose Q (Function.update (Function.update N j₀ unitGraph) ℓ unitGraph)))
    (hszG : graphSize (parGraph G (skeletonCompose P M)) = sz) :
    (∃ (C_o : Graph) (R_o : Set (Fin C_o.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C_o R_o (skeletonCompose Pᶜ K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (M i))) ∧
      Proves GS C_o) ∨
    (∃ (C_o : Graph) (R_o : Set (Fin C_o.card)) (K_X K_Y : Graph) (i : Fin n),
      Derives GS (contextPlug C_o R_o (parGraph K_X K_Y)) G ∧
      Proves GS (parGraph K_X (M i)) ∧
      Proves GS (parGraph K_Y (skeletonCompose P (Function.update M i unitGraph))) ∧
      Proves GS C_o) := by
  let Z := skeletonCompose P M
  have hGcard : G.card = (C.card + B₀.card) + (B₁.card + A.card) := by
    rcases hG with ⟨e⟩; exact e.card_eq
  have hszH' : graphSize (parGraph (parGraph C B₀) (skeletonCompose Q N)) = graphSize H' :=
    (graphSize_eq_of_equiv hH').symm
  rcases (hIH _ hlt).1 hk Q hQne hQ N hN hszH' (proves_of_equiv hH' hpH') with
    ⟨C', R', L, dCB0, hL, hC'⟩ | ⟨C', R', K_X, K_Y, ℓ, dCB0, hX, hY, hC'⟩
  · -- Subcase (b.III.A): `Q(N)` splits via `Qᶜ(L)`
    let L_u := Function.update L j₀ unitGraph
    let N_u := Function.update N j₀ unitGraph
    have hL0A : Proves GS (parGraph (L j₀) A) :=
      proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
        (Classical.choice hNj0)⟩ (hL j₀)
    have hProvesSub : Proves GS (parGraph (parGraph (skeletonCompose Qᶜ L_u) B₁) Z) := by
      have h1 := proves_g_down_skip_empty Q L N j₀ (fun j _ ↦ hN j) (fun j _ ↦ hL j)
      have h2 := proves_of_equiv
        ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
          (Classical.choice hQrem)⟩ h1
      exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm h2
    have hLtSub : SizeLT (graphSize (parGraph (parGraph (skeletonCompose Qᶜ L_u) B₁) Z)) sz := by
      rw [← hszG]; apply sizeLT_of_card_lt
      have hLle : (skeletonCompose Qᶜ L_u).card ≤ (skeletonCompose Qᶜ L).card := by
        change ∑ j : Fin k, (L_u j).card ≤ ∑ j : Fin k, (L j).card
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [L_u]
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self]; exact Nat.zero_le _
        · rw [Function.update_of_ne hj]
      have hCle := derives_GS_card_le dCB0
      change C'.card + (skeletonCompose Qᶜ L).card ≤ C.card + B₀.card at hCle
      change ((skeletonCompose Qᶜ L_u).card + B₁.card) + Z.card < G.card + Z.card
      omega
    have hSub := (hIH _ hLtSub).1 hn P hPne hP M hM rfl hProvesSub
    have dLift : Derives GS (contextPlug C' R' (parGraph (skeletonCompose Qᶜ L_u) B₁)) G := by
      have d1 : Derives GS (skeletonCompose Qᶜ L_u) (parGraph A (skeletonCompose Qᶜ L)) :=
        (derives_compose_update Qᶜ L j₀
          (OpenProves.of_iso FinVertexLabeledGraph.Iso.parComm hL0A)).trans
          (derives_compose_update_par Qᶜ L j₀ A)
      have d2 : Derives GS (parGraph (skeletonCompose Qᶜ L_u) B₁)
          (parGraph (skeletonCompose Qᶜ L) (parGraph B₁ A)) :=
        (OpenDerives.par d1 (OpenDerives.refl GS B₁)).trans
          (OpenDerives.of_iso
            ((FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
              (FinVertexLabeledGraph.Iso.refl B₁)).trans
              (FinVertexLabeledGraph.Iso.parAssoc.trans
                (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
                  FinVertexLabeledGraph.Iso.parComm))))
      have d3 : Derives GS (contextPlug C' R' (parGraph (skeletonCompose Qᶜ L_u) B₁))
          (parGraph (parGraph C B₀) (parGraph B₁ A)) :=
        (OpenDerives.plug C' R' d2).trans
          ((derives_plug_par_right C' R' (skeletonCompose Qᶜ L) (parGraph B₁ A)).trans
            (OpenDerives.par dCB0 (OpenDerives.refl GS _)))
      exact derives_of_equiv_right d3 (graphEquiv_symm hG)
    exact splitPrime_lift_context hC' dLift hSub
  · by_cases hℓ : ℓ = j₀
    · -- Subcase (b.III.B): `ℓ = j₀`
      subst hℓ
      have hXA : Proves GS (parGraph K_X A) :=
        proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
          (Classical.choice hNj0)⟩ hX
      have hProvesSub : Proves GS (parGraph (parGraph K_Y B₁) Z) :=
        OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
          (proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
            (Classical.choice hQrem)⟩ hY)
      have hLtSub : SizeLT (graphSize (parGraph (parGraph K_Y B₁) Z)) sz := by
        rw [← hszG]; apply sizeLT_of_card_lt
        have hCle := derives_GS_card_le dCB0
        change C'.card + (K_X.card + K_Y.card) ≤ C.card + B₀.card at hCle
        change (K_Y.card + B₁.card) + Z.card < G.card + Z.card; omega
      have hSub := (hIH _ hLtSub).1 hn P hPne hP M hM rfl hProvesSub
      have dLift : Derives GS (contextPlug C' R' (parGraph K_Y B₁)) G := by
        have dAdd : Derives GS (parGraph K_Y B₁) (parGraph (parGraph K_X K_Y) (parGraph B₁ A)) := by
          have d0 : Derives GS (parGraph K_Y B₁) (parGraph (parGraph K_X A) (parGraph K_Y B₁)) :=
            (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.emptyPar _).symm).trans
              (OpenDerives.par hXA (OpenDerives.refl GS _))
          have eSw : GraphIso (parGraph (parGraph K_X A) (parGraph K_Y B₁))
              (parGraph (parGraph K_X K_Y) (parGraph B₁ A)) :=
            FinVertexLabeledGraph.Iso.parAssoc.trans
              ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_X)
                (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                  ((FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                    (FinVertexLabeledGraph.Iso.refl B₁)).trans
                    (FinVertexLabeledGraph.Iso.parAssoc.trans
                      (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_Y)
                        FinVertexLabeledGraph.Iso.parComm))))).trans
                FinVertexLabeledGraph.Iso.parAssoc.symm)
          exact d0.trans (OpenDerives.of_iso eSw)
        exact derives_of_equiv_right
          ((OpenDerives.plug C' R' dAdd).trans
            ((derives_plug_par_right C' R' (parGraph K_X K_Y) (parGraph B₁ A)).trans
              (OpenDerives.par dCB0 (OpenDerives.refl GS _))))
          (graphEquiv_symm hG)
      exact splitPrime_lift_context hC' dLift hSub
    · -- Subcase (b.III.C): `ℓ ≠ j₀`
      let N_rem2 := Function.update (Function.update N j₀ unitGraph) ℓ unitGraph
      have hSwapUpd : Function.update (Function.update N ℓ unitGraph) j₀ unitGraph = N_rem2 := by
        funext j; dsimp only [N_rem2]
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self, Function.update_of_ne (Ne.symm hℓ),
          Function.update_self]
        · by_cases hj' : j = ℓ
          · subst hj'; rw [Function.update_of_ne hj, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hj, Function.update_of_ne hj',
              Function.update_of_ne hj', Function.update_of_ne hj]
      -- Pull `N j₀ ≃ A` out of `skeletonCompose Q (Function.update N ℓ unitGraph)` via `ssdr`!
      have hYA : Proves GS (parGraph (parGraph K_Y A) (skeletonCompose Q N_rem2)) := by
        let N_ℓ := Function.update N ℓ unitGraph
        have e1 : GraphIso (skeletonCompose Q N_ℓ)
            (contextPlug (skeletonCompose Q (Function.update N_ℓ j₀ unitGraph)) _ (N_ℓ j₀)) :=
          (FinVertexLabeledGraph.Iso.ofEq (by rw [Function.update_eq_self])).symm.trans
            (composeUpdateAsPlugIso Q N_ℓ j₀ (N_ℓ j₀))
        have dPull : Derives GS (skeletonCompose Q N_ℓ)
            (parGraph (skeletonCompose Q N_rem2) A) :=
          (OpenDerives.of_iso e1).trans
            ((derives_plug_to_par _ _ _).trans
              (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parCongr
                (FinVertexLabeledGraph.Iso.ofEq (by rw [hSwapUpd]))
                ((FinVertexLabeledGraph.Iso.ofEq (Function.update_of_ne (Ne.symm hℓ) _ N)).trans
                  (Classical.choice hNj0)))))
        exact OpenProves.of_iso
          ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
            FinVertexLabeledGraph.Iso.parComm).trans
            FinVertexLabeledGraph.Iso.parAssoc.symm)
          (hY.trans (OpenDerives.par (OpenDerives.refl GS K_Y) dPull))
      -- Helper: `C'[K_X ⅋ (K_Y ⅋ A) ⅋ B₁]_{R'} ⊢ G`.
      have dToG :
          Derives GS (contextPlug C' R' (parGraph K_X (parGraph (parGraph K_Y A) B₁))) G := by
        have eSw : GraphIso (parGraph K_X (parGraph (parGraph K_Y A) B₁))
            (parGraph (parGraph K_X K_Y) (parGraph B₁ A)) :=
          FinVertexLabeledGraph.Iso.parAssoc.symm.trans
            ((FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parAssoc.symm
              (FinVertexLabeledGraph.Iso.refl B₁)).trans
              (FinVertexLabeledGraph.Iso.parAssoc.trans
                (FinVertexLabeledGraph.Iso.parCongr
                  (FinVertexLabeledGraph.Iso.refl (parGraph K_X K_Y))
                  FinVertexLabeledGraph.Iso.parComm)))
        exact derives_of_equiv_right
          ((OpenDerives.plug C' R' (OpenDerives.of_iso eSw)).trans
            ((derives_plug_par_right C' R' (parGraph K_X K_Y) (parGraph B₁ A)).trans
              (OpenDerives.par dCB0 (OpenDerives.refl GS _))))
          (graphEquiv_symm hG)
      obtain ⟨U_ℓ, hUℓ_mod, hUℓ_ne, hUℓ_notFull, hUℓ_eq, hUℓc_eq⟩ := hFib ℓ hℓ
      have hCle := derives_GS_card_le dCB0
      change C'.card + (K_X.card + K_Y.card) ≤ C.card + B₀.card at hCle
      rcases prime_module_remove_classify hn hPne hP hM hUℓ_mod hUℓ_ne hUℓ_notFull with
        ⟨B₁_rem, R_B, hB1_eq, hUc_eq⟩ |
        ⟨m, hUm_eq, hUc_eq⟩ |
        ⟨m, M'_m, R_m, hM'pos, hMm_eq, hUc_eq⟩ |
        ⟨rfl, rfl, M₀'', M₀', M₁'', M₁', hM0, hM1, hUtens, hPosOut, hUc_eq⟩
      · -- Subcase (b.III.C.1): `U_ℓ ⊆ B₁`
        have hProvesSub : Proves GS (parGraph (parGraph (parGraph K_Y A) B₁_rem) Z) :=
          OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
            (proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
              ((Classical.choice (graphEquiv_symm hUℓc_eq)).trans (Classical.choice hUc_eq))⟩ hYA)
        have hLtSub : SizeLT (graphSize (parGraph (parGraph (parGraph K_Y A) B₁_rem) Z)) sz := by
          rw [← hszG]; apply sizeLT_of_card_lt
          have hB1c : B₁.card = B₁_rem.card + (N ℓ).card := by
            rcases hB1_eq with ⟨e1⟩; rcases hUℓ_eq with ⟨e2⟩
            have hc1 := e1.card_eq; have hc2 := e2.card_eq
            change B₁.card = B₁_rem.card + ((parGraph B₁ Z).induce U_ℓ).card at hc1
            change ((parGraph B₁ Z).induce U_ℓ).card = (N ℓ).card at hc2
            omega
          have hNpos := hN ℓ
          change ((K_Y.card + A.card) + B₁_rem.card) + Z.card < G.card + Z.card; omega
        have hSub := (hIH _ hLtSub).1 hn P hPne hP M hM rfl hProvesSub
        have dB1 : Derives GS B₁_rem (parGraph K_X B₁) := by
          have hX_U : Proves GS (parGraph K_X ((parGraph B₁ Z).induce U_ℓ)) :=
            proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
              (Classical.choice (graphEquiv_symm hUℓ_eq))⟩ hX
          have d1 : Derives GS B₁_rem
              (contextPlug B₁_rem R_B (parGraph K_X ((parGraph B₁ Z).induce U_ℓ))) :=
            (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugEmpty B₁_rem R_B).symm).trans
              (OpenDerives.plug B₁_rem R_B hX_U)
          exact derives_of_equiv_right
            (d1.trans (derives_plug_par_left B₁_rem R_B K_X _))
            ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_X)
              (Classical.choice (graphEquiv_symm hB1_eq))⟩
        have dLift : Derives GS (contextPlug C' R' (parGraph (parGraph K_Y A) B₁_rem)) G :=
          (OpenDerives.plug C' R'
            ((OpenDerives.par (OpenDerives.refl GS _) dB1).trans
              (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                ((FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                  (FinVertexLabeledGraph.Iso.refl B₁)).trans
                  FinVertexLabeledGraph.Iso.parAssoc))))).trans dToG
        exact splitPrime_lift_context hC' dLift hSub
      · -- Subcase (b.III.C.2): `U_ℓ = M m` (closes directly into Branch 2!)
        have hXM : Proves GS (parGraph K_X (M m)) :=
          proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
            ((Classical.choice (graphEquiv_symm hUℓ_eq)).trans (Classical.choice hUm_eq))⟩ hX
        have hYM : Proves GS (parGraph (parGraph (parGraph K_Y A) B₁)
            (skeletonCompose P (Function.update M m unitGraph))) :=
          OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
            (proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
              ((Classical.choice (graphEquiv_symm hUℓc_eq)).trans (Classical.choice hUc_eq))⟩ hYA)
        exact Or.inr ⟨C', R', K_X, parGraph (parGraph K_Y A) B₁, m, dToG, hXM, hYM, hC'⟩
      · -- Subcase (b.III.C.3): `U_ℓ ⊊ M m`
        let M_upd := Function.update M m M'_m
        have hMupd : ∀ i, 0 < (M_upd i).card := fun i ↦ by
          dsimp only [M_upd]
          by_cases hi : i = m
          · subst hi; rw [Function.update_self]; exact hM'pos
          · rw [Function.update_of_ne hi]; exact hM i
        have hProvesSub : Proves GS (parGraph (parGraph (parGraph K_Y A) B₁)
            (skeletonCompose P M_upd)) :=
          OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
            (proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
              ((Classical.choice (graphEquiv_symm hUℓc_eq)).trans (Classical.choice hUc_eq))⟩ hYA)
        have hLtSub : SizeLT (graphSize (parGraph (parGraph (parGraph K_Y A) B₁)
            (skeletonCompose P M_upd))) sz := by
          rw [← hszG]; apply sizeLT_of_card_lt
          have hMmc : (M m).card = M'_m.card + (N ℓ).card := by
            rcases hMm_eq with ⟨e1⟩; rcases hUℓ_eq with ⟨e2⟩
            have hc1 := e1.card_eq; have hc2 := e2.card_eq
            change (M m).card = M'_m.card + ((parGraph B₁ Z).induce U_ℓ).card at hc1
            change ((parGraph B₁ Z).induce U_ℓ).card = (N ℓ).card at hc2
            omega
          have hZlt : (skeletonCompose P M_upd).card < Z.card := by
            change ∑ i : Fin n, (M_upd i).card < ∑ i : Fin n, (M i).card
            have hle : ∀ i ∈ Finset.univ, (M_upd i).card ≤ (M i).card := fun i _ ↦ by
              dsimp only [M_upd]
              by_cases hi : i = m
              · subst hi; rw [Function.update_self]; omega
              · rw [Function.update_of_ne hi]
            refine Finset.sum_lt_sum hle ⟨m, Finset.mem_univ m, ?_⟩
            dsimp only [M_upd]; rw [Function.update_self]; have := hN ℓ; omega
          change ((K_Y.card + A.card) + B₁.card) + (skeletonCompose P M_upd).card < G.card + Z.card
          omega
        have dMm : Derives GS M'_m (parGraph K_X (M m)) := by
          have hX_U : Proves GS (parGraph K_X ((parGraph B₁ Z).induce U_ℓ)) :=
            proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
              (Classical.choice (graphEquiv_symm hUℓ_eq))⟩ hX
          have d1 : Derives GS M'_m
              (contextPlug M'_m R_m (parGraph K_X ((parGraph B₁ Z).induce U_ℓ))) :=
            (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugEmpty M'_m R_m).symm).trans
              (OpenDerives.plug M'_m R_m hX_U)
          exact derives_of_equiv_right
            (d1.trans (derives_plug_par_left M'_m R_m K_X _))
            ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_X)
              (Classical.choice (graphEquiv_symm hMm_eq))⟩
        rcases (hIH _ hLtSub).1 hn P hPne hP M_upd hMupd rfl hProvesSub with
          ⟨C'', R'', K, dSub, hK, hC''⟩ | ⟨C'', R'', L_X, L_Y, i, dSub, hLX, hLY, hC''⟩
        · obtain ⟨C_o, R_o, hCo, hNest⟩ := context_nest (R' := R') (R'' := R'') hC' hC''
          let K' := Function.update K m (parGraph K_X (K m))
          refine Or.inl ⟨C_o, R_o, K', ?_, ?_, hCo⟩
          · have dPull : Derives GS (skeletonCompose Pᶜ K') (parGraph K_X (skeletonCompose Pᶜ K)) :=
              derives_compose_update_par Pᶜ K m K_X
            exact derives_of_equiv_left (hNest _)
              ((OpenDerives.plug C' R'
                ((OpenDerives.plug C'' R'' dPull).trans
                  ((derives_plug_par_left C'' R'' K_X (skeletonCompose Pᶜ K)).trans
                    (OpenDerives.par (OpenDerives.refl GS K_X) dSub)))).trans dToG)
          · intro i; dsimp only [K']
            by_cases hi : i = m
            · subst hi; rw [Function.update_self]
              have hKm : Proves GS (parGraph (K i) M'_m) := by
                have := hK i; dsimp only [M_upd] at this; rwa [Function.update_self] at this
              exact OpenProves.of_iso
                (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                  (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                    (FinVertexLabeledGraph.Iso.refl _)))
                (hKm.trans (OpenDerives.par (OpenDerives.refl GS (K i)) dMm))
            · rw [Function.update_of_ne hi]
              have := hK i; dsimp only [M_upd] at this; rwa [Function.update_of_ne hi] at this
        · obtain ⟨C_o, R_o, hCo, hNest⟩ := context_nest (R' := R') (R'' := R'') hC' hC''
          by_cases hi : i = m
          · subst hi
            have hLX' : Proves GS (parGraph (parGraph L_X K_X) (M i)) := by
              have h1 : Proves GS (parGraph L_X M'_m) := by
                dsimp only [M_upd] at hLX; rwa [Function.update_self] at hLX
              exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
                (h1.trans (OpenDerives.par (OpenDerives.refl GS L_X) dMm))
            have hLY' : Proves GS (parGraph L_Y (skeletonCompose P (Function.update M i unitGraph)))
                := by
              have hEq : Function.update M_upd i unitGraph = Function.update M i unitGraph :=
                Function.update_idem _ _ _
              rwa [hEq] at hLY
            have eSw : GraphIso (parGraph (parGraph L_X K_X) L_Y)
                (parGraph K_X (parGraph L_X L_Y)) :=
              (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                (FinVertexLabeledGraph.Iso.refl L_Y)).trans FinVertexLabeledGraph.Iso.parAssoc
            exact Or.inr ⟨C_o, R_o, parGraph L_X K_X, L_Y, i,
              derives_of_equiv_left (hNest _)
                ((OpenDerives.plug C' R'
                  ((OpenDerives.plug C'' R'' (OpenDerives.of_iso eSw)).trans
                    ((derives_plug_par_left C'' R'' K_X (parGraph L_X L_Y)).trans
                      (OpenDerives.par (OpenDerives.refl GS K_X) dSub)))).trans dToG),
              hLX', hLY', hCo⟩
          · have hLX' : Proves GS (parGraph L_X (M i)) := by
              dsimp only [M_upd] at hLX; rwa [Function.update_of_ne hi] at hLX
            have hLY' : Proves GS (parGraph (parGraph L_Y K_X)
                (skeletonCompose P (Function.update M i unitGraph))) := by
              let M_i := Function.update M i unitGraph
              have hEq : Function.update M_upd i unitGraph = Function.update M_i m M'_m := by
                funext j; dsimp only [M_upd, M_i]
                by_cases hj : j = i
                · subst hj; rw [Function.update_self, Function.update_of_ne hi,
                  Function.update_self]
                · by_cases hjm : j = m
                  · subst hjm
                    rw [Function.update_of_ne hj, Function.update_self, Function.update_self]
                  · rw [Function.update_of_ne hj, Function.update_of_ne hjm,
                      Function.update_of_ne hjm, Function.update_of_ne hj]
              rw [hEq] at hLY
              have dFib : Derives GS (skeletonCompose P (Function.update M_i m M'_m))
                  (parGraph K_X (skeletonCompose P M_i)) :=
                (OpenDerives.compose P (fun j ↦
                  if hjm : j = m then by
                    subst hjm
                    rw [Function.update_self, Function.update_self]
                    have hMi_m : M_i j = M j := Function.update_of_ne (Ne.symm hi) _ M
                    rw [hMi_m]
                    exact dMm
                  else by
                    rw [Function.update_of_ne hjm, Function.update_of_ne hjm]
                    exact OpenDerives.refl GS (M_i j))).trans
                  (derives_compose_update_par P M_i m K_X)
              exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
                (hLY.trans (OpenDerives.par (OpenDerives.refl GS L_Y) dFib))
            have eSw : GraphIso (parGraph L_X (parGraph L_Y K_X))
                (parGraph K_X (parGraph L_X L_Y)) :=
              FinVertexLabeledGraph.Iso.parAssoc.symm.trans FinVertexLabeledGraph.Iso.parComm
            exact Or.inr ⟨C_o, R_o, L_X, parGraph L_Y K_X, i,
              derives_of_equiv_left (hNest _)
                ((OpenDerives.plug C' R'
                  ((OpenDerives.plug C'' R'' (OpenDerives.of_iso eSw)).trans
                    ((derives_plug_par_left C'' R'' K_X (parGraph L_X L_Y)).trans
                      (OpenDerives.par (OpenDerives.refl GS K_X) dSub)))).trans dToG),
              hLX', hLY', hCo⟩
      · -- Subcase (b.III.C.4): `n = 2, P = ⊤`, 4-way tensor split!
        have hXT : Proves GS (parGraph K_X (tensGraph M₀' M₁')) :=
          proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
            ((Classical.choice (graphEquiv_symm hUℓ_eq)).trans (Classical.choice hUtens))⟩ hX
        have hYT : Proves GS (parGraph (parGraph (parGraph K_Y A) B₁) (tensGraph M₀'' M₁'')) :=
          OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
            (proves_of_equiv ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
              ((Classical.choice (graphEquiv_symm hUℓc_eq)).trans (Classical.choice hUc_eq))⟩ hYA)
        have hZcard : Z.card = (tensGraph M₀'' M₁'').card + (tensGraph M₀' M₁').card := by
          rcases hM0 with ⟨e0⟩; rcases hM1 with ⟨e1⟩
          have hc0 := e0.card_eq; have hc1 := e1.card_eq
          change (M 0).card = M₀''.card + M₀'.card at hc0
          change (M 1).card = M₁''.card + M₁'.card at hc1
          have hZc : Z.card = (M 0).card + (M 1).card := by
            change ∑ i : Fin 2, (M i).card = _; rw [Fin.sum_univ_two]
          change Z.card = (M₀''.card + M₁''.card) + (M₀'.card + M₁'.card); omega
        have hPosIn : 0 < (tensGraph M₀' M₁').card := by
          rcases hUℓ_eq with ⟨e1⟩; rcases hUtens with ⟨e2⟩
          have hc := (e1.symm.trans e2).card_eq
          change (N ℓ).card = (tensGraph M₀' M₁').card at hc
          have := hN ℓ; omega
        have hLtX : SizeLT (graphSize (parGraph K_X (tensGraph M₀' M₁'))) sz := by
          rw [← hszG]; apply sizeLT_of_card_lt
          change K_X.card + (tensGraph M₀' M₁').card < G.card + Z.card; omega
        have hLtY : SizeLT
            (graphSize (parGraph (parGraph (parGraph K_Y A) B₁) (tensGraph M₀'' M₁''))) sz := by
          rw [← hszG]; apply sizeLT_of_card_lt
          change ((K_Y.card + A.card) + B₁.card) + (tensGraph M₀'' M₁'').card < G.card + Z.card
          omega
        obtain ⟨C₃, R₃, K₀', K₁', d3, h0', h1', hC₃⟩ :=
          splitTens_of_splitPrime (hIH _ hLtX).1 rfl hXT
        obtain ⟨C₂, R₂, K₀'', K₁'', d2, h0'', h1'', hC₂⟩ :=
          splitTens_of_splitPrime (hIH _ hLtY).1 rfl hYT
        have dToG_sw : Derives GS (contextPlug C' R'
            (parGraph (parGraph (parGraph K_Y A) B₁) K_X)) G :=
          (OpenDerives.plug C' R' (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parComm)).trans dToG
        exact Or.inl (tens_split_four_way hM0 hM1 hC' hC₂ hC₃ dToG_sw d2 d3 h0'' h1'' h0' h1')

/-- Prime-splitting inductive step: proves `SplitPrimePred sz` from `SplitAllPred` at all strictly
smaller sizes `sz' < sz`. -/
public theorem splitPrime_step {sz : ℕ × ℕ} (hIH : ∀ sz', SizeLT sz' sz → SplitAllPred sz') :
    SplitPrimePred sz := by
  intro G n hn P hPne hP M hM hsz hp
  let Z := skeletonCompose P M
  have hZconn : Z.graph.Connected := prime_compose_connected hn P hPne hP M hM
  have hZcard2 : 2 ≤ Z.card := by
    change 2 ≤ ∑ i : Fin n, (M i).card
    have hle : ∑ _i : Fin n, 1 ≤ ∑ i : Fin n, (M i).card :=
      Finset.sum_le_sum fun i _ ↦ hM i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    exact hn.trans hle
  have hZpos : 0 < Z.card := by omega
  rcases proves_GS_inv hp with eEmpty | ⟨H', hpH', hstep, hszLT⟩
  · exfalso
    change G.card + Z.card = 0 at eEmpty; omega
  have hlt : SizeLT (graphSize H') sz := by
    rw [← hsz]; exact sizeLT_iff_graphSizeLT.mpr hszLT
  rcases plug_eq_par_connected_classify hZconn hstep with
    ⟨G', hstepG', hH'⟩ |
    ⟨C', R', A₀, B₀, r, hr, hab, ⟨eZ⟩, ⟨eH'⟩⟩ |
    ⟨C, B_G, A₀, B₀, r, hr, hab, hBGpos, hG, ⟨eB0⟩, hH'⟩
  · -- Case (a1): step strictly inside `G`
    have hsz' : graphSize (parGraph G' Z) = graphSize H' := (graphSize_eq_of_equiv hH').symm
    rcases (hIH _ hlt).1 hn P hPne hP M hM hsz' (proves_of_equiv hH' hpH') with
      ⟨C, R, K, dG', hK, hC⟩ | ⟨C, R, K_X, K_Y, i, dG', hX, hY, hC⟩
    · exact Or.inl ⟨C, R, K, dG'.trans hstepG'.to_derives, hK, hC⟩
    · exact Or.inr ⟨C, R, K_X, K_Y, i, dG'.trans hstepG'.to_derives, hX, hY, hC⟩
  · -- Case (a2) / Case (d) (empty `N`): step strictly inside `Z = P(M)`
    rcases prime_inside_step_classify hr hab hn hPne hP hM eZ eH' with
      ⟨i, M', hstepM', hH'⟩ | ⟨G', N, hG, hH'⟩
    · by_cases hM'0 : M'.card = 0
      · -- Base case `M'.card = 0`: `M i` is provable directly!
        have hMi : Proves GS (M i) := (proves_of_card_zero hM'0).trans hstepM'.to_derives
        have hY : Proves GS (parGraph G (skeletonCompose P (Function.update M i unitGraph))) := by
          have eFam : ∀ j : Fin n,
              GraphIso (Function.update M i M' j) (Function.update M i unitGraph j) := fun j ↦
            if hj : j = i then by
              subst hj
              exact (FinVertexLabeledGraph.Iso.ofEq (Function.update_self j M' M)).trans
                ((isoEmptyOfCardZero hM'0).trans
                  (FinVertexLabeledGraph.Iso.ofEq (Function.update_self j unitGraph M).symm))
            else
              FinVertexLabeledGraph.Iso.ofEq (by
                rw [Function.update_of_ne hj, Function.update_of_ne hj])
          exact OpenProves.of_iso
            (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl G)
              (FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := P)) eFam))
            (proves_of_equiv hH' hpH')
        refine Or.inr ⟨unitGraph, ∅, unitGraph, G, i, ?_, ?_, hY, proves_unit⟩
        · exact OpenDerives.of_iso
            ((FinVertexLabeledGraph.Iso.plugEmptySet unitGraph (parGraph unitGraph G)).trans
              ((FinVertexLabeledGraph.Iso.emptyPar (parGraph unitGraph G)).trans
                (FinVertexLabeledGraph.Iso.emptyPar G)))
        · exact OpenProves.of_iso (FinVertexLabeledGraph.Iso.emptyPar (M i)).symm hMi
      · have hM'pos : 0 < M'.card := Nat.pos_of_ne_zero hM'0
        let M_upd := Function.update M i M'
        have hMupd : ∀ j, 0 < (M_upd j).card := fun j ↦ by
          dsimp only [M_upd]
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]; exact hM'pos
          · rw [Function.update_of_ne hj]; exact hM j
        have hsz' : graphSize (parGraph G (skeletonCompose P M_upd)) = graphSize H' :=
          (graphSize_eq_of_equiv hH').symm
        rcases (hIH _ hlt).1 hn P hPne hP M_upd hMupd hsz' (proves_of_equiv hH' hpH') with
          ⟨C, R, K, dG, hK, hC⟩ | ⟨C, R, K_X, K_Y, j, dG, hX, hY, hC⟩
        · refine Or.inl ⟨C, R, K, dG, fun j ↦ ?_, hC⟩
          by_cases hj : j = i
          · subst hj
            have h1 : Proves GS (parGraph (K j) M') := by
              have := hK j; dsimp only [M_upd] at this; rwa [Function.update_self] at this
            exact h1.trans (OpenDerives.par (OpenDerives.refl GS (K j)) hstepM'.to_derives)
          · have := hK j; dsimp only [M_upd] at this; rwa [Function.update_of_ne hj] at this
        · by_cases hj : j = i
          · subst hj
            have hX' : Proves GS (parGraph K_X (M j)) := by
              dsimp only [M_upd] at hX; rw [Function.update_self] at hX
              exact hX.trans (OpenDerives.par (OpenDerives.refl GS K_X) hstepM'.to_derives)
            have hY' : Proves GS (parGraph K_Y (skeletonCompose P (Function.update M j unitGraph)))
                := by
              have hEq : Function.update M_upd j unitGraph = Function.update M j unitGraph :=
                Function.update_idem _ _ _
              rwa [hEq] at hY
            exact Or.inr ⟨C, R, K_X, K_Y, j, dG, hX', hY', hC⟩
          · have hX' : Proves GS (parGraph K_X (M j)) := by
              dsimp only [M_upd] at hX; rwa [Function.update_of_ne hj] at hX
            have hY' : Proves GS (parGraph K_Y (skeletonCompose P (Function.update M j unitGraph)))
                := by
              have dComp : Derives GS (skeletonCompose P (Function.update M_upd j unitGraph))
                  (skeletonCompose P (Function.update M j unitGraph)) :=
                OpenDerives.compose P (fun l ↦
                  if hl : l = j then by
                    subst hl; rw [Function.update_self, Function.update_self]
                    exact OpenDerives.refl GS unitGraph
                  else if hli : l = i then by
                    subst hli
                    rw [Function.update_of_ne hl, Function.update_of_ne hl]
                    dsimp only [M_upd]; rw [Function.update_self]
                    exact hstepM'.to_derives
                  else by
                    rw [Function.update_of_ne hl, Function.update_of_ne hl]
                    dsimp only [M_upd]; rw [Function.update_of_ne hli]
                    exact OpenDerives.refl GS (M l))
              exact hY.trans (OpenDerives.par (OpenDerives.refl GS K_Y) dComp)
            exact Or.inr ⟨C, R, K_X, K_Y, j, dG, hX', hY', hC⟩
    · exact Or.inl (case_d_finish hIH hM hlt hpH' hG hH')
  · -- Top-level rule `r ∈ GS` with `B₀ ≃ parGraph B_G Z`, `G ≃ parGraph C B_G`, `H' ≃ C ⅋ A₀`
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · -- `r = ai_down`: impossible since `B₀.card = 2 < B_G.card + Z.card`
      rcases hab with ⟨a, rfl, rfl⟩
      have hc := eB0.card_eq
      change 1 + 1 = B_G.card + Z.card at hc; omega
    · -- `r = ssdr`: `A₀ = contextPlug B S A`, `B₀ = parGraph B A`
      rcases hab with ⟨B, S, A, hS, hApos, rfl, rfl⟩
      rcases par_connected_subset_of_par_iso hZpos hZconn eB0 with
        ⟨B', eB, hBG_eq, _⟩ | ⟨A', eA, hBG_eq, _⟩
      · -- `Z` lies inside `B`: `B ≃ parGraph B' Z`, `B_G ≃ parGraph B' A`.
        let S_B' : Set (Fin B'.card) :=
          {b | eB.symm ((FinVertexLabeledGraph.parIso B' Z).symm (.inl b)) ∈ S}
        let S_Z : Set (Fin Z.card) :=
          {z | eB.symm ((FinVertexLabeledGraph.parIso B' Z).symm (.inr z)) ∈ S}
        let S_par : Set (Fin (parGraph B' Z).card) :=
          {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z)}
        have hS_iff : ∀ b : Fin B.card, b ∈ S ↔ eB b ∈ S_par := by
          intro b
          change b ∈ S ↔ (finSumFinEquiv.symm (eB b)).elim (· ∈ S_B') (· ∈ S_Z)
          rcases h : FinVertexLabeledGraph.parIso B' Z (eB b) with b' | z
          · have h' : finSumFinEquiv.symm (eB b) = .inl b' := h
            rw [h']; dsimp only [Sum.elim_inl]
            have hEq : eB.symm ((FinVertexLabeledGraph.parIso B' Z).symm (.inl b')) = b := by
              rw [← h, (FinVertexLabeledGraph.parIso B' Z).symm_apply_apply, eB.symm_apply_apply]
            change b ∈ S ↔ eB.symm ((FinVertexLabeledGraph.parIso B' Z).symm (.inl b')) ∈ S
            rw [hEq]
          · have h' : finSumFinEquiv.symm (eB b) = .inr z := h
            rw [h']; dsimp only [Sum.elim_inr]
            have hEq : eB.symm ((FinVertexLabeledGraph.parIso B' Z).symm (.inr z)) = b := by
              rw [← h, (FinVertexLabeledGraph.parIso B' Z).symm_apply_apply, eB.symm_apply_apply]
            change b ∈ S ↔ eB.symm ((FinVertexLabeledGraph.parIso B' Z).symm (.inr z)) ∈ S
            rw [hEq]
        have hH'par : GraphEquiv H' (parGraph C (contextPlug (parGraph B' Z) S_par A)) :=
          ⟨(Classical.choice hH').trans (FinVertexLabeledGraph.Iso.parCongr
            (FinVertexLabeledGraph.Iso.refl C)
            (FinVertexLabeledGraph.Iso.plugCongr eB (FinVertexLabeledGraph.Iso.refl A) hS_iff))⟩
        have hG_eq : GraphEquiv G (parGraph C (parGraph B' A)) :=
          ⟨(Classical.choice hG).trans (FinVertexLabeledGraph.Iso.parCongr
            (FinVertexLabeledGraph.Iso.refl C) (Classical.choice hBG_eq))⟩
        by_cases hSZ_ne : S_Z.Nonempty
        · by_cases hSZ_univ : S_Z = Set.univ
          · -- `S_Z = Set.univ`: Case (c) via `ssdr_left_univ_to_plug`!
            obtain ⟨G', R', dG', hPlug⟩ := ssdr_left_univ_to_plug (C := C) (B' := B') (Z := Z)
              (S_B' := S_B') hApos
            have hH'plug : GraphEquiv H' (contextPlug G' R' Z) := by
              have eEq : GraphIso (contextPlug (parGraph B' Z) S_par A)
                  (contextPlug (parGraph B' Z)
                    {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (fun _ ↦ True)} A) :=
                FinVertexLabeledGraph.Iso.plugCongr (FinVertexLabeledGraph.Iso.refl _)
                  (FinVertexLabeledGraph.Iso.refl A) (fun v ↦ by
                    change (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z) ↔
                      (finSumFinEquiv.symm v).elim (· ∈ S_B') (fun _ ↦ True)
                    rcases finSumFinEquiv.symm v with b' | z
                    · rfl
                    · simp [hSZ_univ])
              exact ⟨(Classical.choice hH'par).trans
                ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C) eEq).trans
                  (Classical.choice hPlug))⟩
            exact case_c_finish hIH hn P hPne hP M hM hlt hpH'
              (derives_of_equiv_right dG' (graphEquiv_symm hG_eq)) hH'plug
          · -- `S_Z` nonempty proper: Case (b)!
            rcases prime_ssdr_left_classify hn hPne hP hM hApos hSZ_ne hSZ_univ with
              ⟨m, S_m, hW_bI⟩ |
              ⟨rfl, rfl, M₀'', M₀', M₁'', M₁', S_U, hM0, hM1, hPosOut, hPosIn, hW_bII⟩ |
              ⟨B₀, B₁, k, Q, N, j₀, hk, hQne, hQ, hN, hB'_sp, hW_bIII, hNj0, hQrem, hFib⟩
            · -- Case (b.I)
              let M_upd := Function.update M m (contextPlug (M m) S_m A)
              have hMupd : ∀ i, 0 < (M_upd i).card := fun i ↦ by
                dsimp only [M_upd]
                by_cases hi : i = m
                · subst hi; rw [Function.update_self]
                  change 0 < (M i).card + A.card; omega
                · rw [Function.update_of_ne hi]; exact hM i
              have hH'bI : GraphEquiv H' (parGraph (parGraph C B') (skeletonCompose P M_upd)) :=
                ⟨(Classical.choice hH'par).trans
                  ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
                    (Classical.choice hW_bI)).trans FinVertexLabeledGraph.Iso.parAssoc.symm)⟩
              have hsz' : graphSize (parGraph (parGraph C B') (skeletonCompose P M_upd)) =
                  graphSize H' := (graphSize_eq_of_equiv hH'bI).symm
              have hG_CB'A : GraphEquiv G (parGraph A (parGraph C B')) :=
                ⟨(Classical.choice hG_eq).trans (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                  FinVertexLabeledGraph.Iso.parComm)⟩
              have dMmA : Derives GS (contextPlug (M m) S_m A) (parGraph (M m) A) :=
                derives_plug_to_par (M m) A S_m
              rcases (hIH _ hlt).1 hn P hPne hP M_upd hMupd hsz' (proves_of_equiv hH'bI hpH') with
                ⟨C', R', K, dCB', hK, hC'⟩ | ⟨C', R', K_X, K_Y, i, dCB', hX, hY, hC'⟩
              · let K' := Function.update K m (parGraph A (K m))
                refine Or.inl ⟨C', R', K', ?_, ?_, hC'⟩
                · exact derives_of_equiv_right
                    ((OpenDerives.plug C' R' (derives_compose_update_par Pᶜ K m A)).trans
                      ((derives_plug_par_left C' R' A (skeletonCompose Pᶜ K)).trans
                        (OpenDerives.par (OpenDerives.refl GS A) dCB')))
                    (graphEquiv_symm hG_CB'A)
                · intro i; dsimp only [K']
                  by_cases hi : i = m
                  · subst hi; rw [Function.update_self]
                    have hKm : Proves GS (parGraph (K i) (contextPlug (M i) S_m A)) := by
                      have := hK i; dsimp only [M_upd] at this; rwa [Function.update_self] at this
                    exact OpenProves.of_iso
                      ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
                        FinVertexLabeledGraph.Iso.parComm).trans
                        (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                          (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                            (FinVertexLabeledGraph.Iso.refl _))))
                      (hKm.trans (OpenDerives.par (OpenDerives.refl GS (K i)) dMmA))
                  · rw [Function.update_of_ne hi]
                    have := hK i; dsimp only [M_upd] at this; rwa [Function.update_of_ne hi] at this
              · by_cases hi : i = m
                · subst hi
                  have hX' : Proves GS (parGraph (parGraph K_X A) (M i)) := by
                    dsimp only [M_upd] at hX; rw [Function.update_self] at hX
                    exact OpenProves.of_iso
                      ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
                        FinVertexLabeledGraph.Iso.parComm).trans
                        FinVertexLabeledGraph.Iso.parAssoc.symm)
                      (hX.trans (OpenDerives.par (OpenDerives.refl GS K_X) dMmA))
                  have hY' : Proves GS (parGraph K_Y
                      (skeletonCompose P (Function.update M i unitGraph))) := by
                    have hEq : Function.update M_upd i unitGraph = Function.update M i unitGraph :=
                      Function.update_idem _ _ _
                    rwa [hEq] at hY
                  have eSw : GraphIso (parGraph (parGraph K_X A) K_Y)
                      (parGraph A (parGraph K_X K_Y)) :=
                    (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                      (FinVertexLabeledGraph.Iso.refl K_Y)).trans FinVertexLabeledGraph.Iso.parAssoc
                  exact Or.inr ⟨C', R', parGraph K_X A, K_Y, i,
                    derives_of_equiv_right
                      ((OpenDerives.plug C' R' (OpenDerives.of_iso eSw)).trans
                        ((derives_plug_par_left C' R' A (parGraph K_X K_Y)).trans
                          (OpenDerives.par (OpenDerives.refl GS A) dCB')))
                      (graphEquiv_symm hG_CB'A),
                    hX', hY', hC'⟩
                · have hX' : Proves GS (parGraph K_X (M i)) := by
                    dsimp only [M_upd] at hX; rwa [Function.update_of_ne hi] at hX
                  have hY' : Proves GS (parGraph (parGraph K_Y A)
                      (skeletonCompose P (Function.update M i unitGraph))) := by
                    let M_i := Function.update M i unitGraph
                    have hEq : Function.update M_upd i unitGraph =
                        Function.update M_i m (contextPlug (M m) S_m A) := by
                      funext j; dsimp only [M_upd, M_i]
                      by_cases hj : j = i
                      · subst hj
                        rw [Function.update_self, Function.update_of_ne hi, Function.update_self]
                      · by_cases hjm : j = m
                        · subst hjm
                          rw [Function.update_of_ne hj, Function.update_self, Function.update_self]
                        · rw [Function.update_of_ne hj, Function.update_of_ne hjm,
                            Function.update_of_ne hjm, Function.update_of_ne hj]
                    rw [hEq] at hY
                    have dFib : Derives GS
                        (skeletonCompose P (Function.update M_i m (contextPlug (M m) S_m A)))
                        (parGraph A (skeletonCompose P M_i)) :=
                      (OpenDerives.compose P (fun j ↦
                        if hjm : j = m then by
                          subst hjm
                          rw [Function.update_self, Function.update_self]
                          have hMim : M_i j = M j := Function.update_of_ne (Ne.symm hi) _ M
                          rw [hMim]
                          exact dMmA.trans (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parComm)
                        else by
                          rw [Function.update_of_ne hjm, Function.update_of_ne hjm]
                          exact OpenDerives.refl GS (M_i j))).trans
                        (derives_compose_update_par P M_i m A)
                    exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
                      (hY.trans (OpenDerives.par (OpenDerives.refl GS K_Y) dFib))
                  have eSw : GraphIso (parGraph K_X (parGraph K_Y A))
                      (parGraph A (parGraph K_X K_Y)) :=
                    FinVertexLabeledGraph.Iso.parAssoc.symm.trans FinVertexLabeledGraph.Iso.parComm
                  exact Or.inr ⟨C', R', K_X, parGraph K_Y A, i,
                    derives_of_equiv_right
                      ((OpenDerives.plug C' R' (OpenDerives.of_iso eSw)).trans
                        ((derives_plug_par_left C' R' A (parGraph K_X K_Y)).trans
                          (OpenDerives.par (OpenDerives.refl GS A) dCB')))
                      (graphEquiv_symm hG_CB'A),
                    hX', hY', hC'⟩
            · -- Case (b.II): `n = 2, P = ⊤`, 4-way tensor split!
              let X := tensGraph M₀'' M₁''
              let Y := contextPlug (tensGraph M₀' M₁') S_U A
              have hH'bII : GraphEquiv H' (parGraph (parGraph C B') (tensGraph X Y)) :=
                ⟨(Classical.choice hH'par).trans
                  ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
                    (Classical.choice hW_bII)).trans FinVertexLabeledGraph.Iso.parAssoc.symm)⟩
              have hsz' : graphSize (parGraph (parGraph C B') (tensGraph X Y)) = graphSize H' :=
                (graphSize_eq_of_equiv hH'bII).symm
              obtain ⟨C₁, R₁, K_X, K_Y, dCB', hKX, hKY, hC₁⟩ :=
                splitTens_of_splitPrime (hIH _ hlt).1 hsz' (proves_of_equiv hH'bII hpH')
              have hKY' : Proves GS (parGraph (parGraph K_Y A) (tensGraph M₀' M₁')) :=
                OpenProves.of_iso
                  ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
                    FinVertexLabeledGraph.Iso.parComm).trans
                    FinVertexLabeledGraph.Iso.parAssoc.symm)
                  (hKY.trans (OpenDerives.par (OpenDerives.refl GS K_Y)
                    (derives_plug_to_par (tensGraph M₀' M₁') A S_U)))
              have hGcard : G.card = C.card + (B'.card + A.card) := by
                rcases hG_eq with ⟨e⟩; exact e.card_eq
              have hZcard : Z.card = X.card + (tensGraph M₀' M₁').card := by
                rcases hM0 with ⟨e0⟩; rcases hM1 with ⟨e1⟩
                have hc0 := e0.card_eq; have hc1 := e1.card_eq
                change (M 0).card = M₀''.card + M₀'.card at hc0
                change (M 1).card = M₁''.card + M₁'.card at hc1
                have hZc : Z.card = (M 0).card + (M 1).card := by
                  change ∑ i : Fin 2, (M i).card = _; rw [Fin.sum_univ_two]
                change Z.card = (M₀''.card + M₁''.card) + (M₀'.card + M₁'.card); omega
              have hCle := derives_GS_card_le dCB'
              change C₁.card + (K_X.card + K_Y.card) ≤ C.card + B'.card at hCle
              have hLtX : SizeLT (graphSize (parGraph K_X X)) sz := by
                rw [← hsz]; apply sizeLT_of_card_lt
                change K_X.card + X.card < G.card + Z.card; omega
              have hLtY : SizeLT (graphSize (parGraph (parGraph K_Y A) (tensGraph M₀' M₁'))) sz :=
                by
                  rw [← hsz]; apply sizeLT_of_card_lt
                  have hXeq : X.card = (tensGraph M₀'' M₁'').card := rfl
                  change (K_Y.card + A.card) + (tensGraph M₀' M₁').card < G.card + Z.card; omega
              obtain ⟨C₂, R₂, K₀'', K₁'', d2, h0'', h1'', hC₂⟩ :=
                splitTens_of_splitPrime (hIH _ hLtX).1 rfl hKX
              obtain ⟨C₃, R₃, K₀', K₁', d3, h0', h1', hC₃⟩ :=
                splitTens_of_splitPrime (hIH _ hLtY).1 rfl hKY'
              have d1 : Derives GS (contextPlug C₁ R₁ (parGraph K_X (parGraph K_Y A))) G := by
                have eSw : GraphIso (parGraph K_X (parGraph K_Y A))
                    (parGraph (parGraph K_X K_Y) A) := FinVertexLabeledGraph.Iso.parAssoc.symm
                have hG_A : GraphEquiv G (parGraph (parGraph C B') A) :=
                  ⟨(Classical.choice hG_eq).trans FinVertexLabeledGraph.Iso.parAssoc.symm⟩
                exact derives_of_equiv_right
                  ((OpenDerives.plug C₁ R₁ (OpenDerives.of_iso eSw)).trans
                    ((derives_plug_par_right C₁ R₁ (parGraph K_X K_Y) A).trans
                      (OpenDerives.par dCB' (OpenDerives.refl GS A))))
                  (graphEquiv_symm hG_A)
              exact Or.inl (tens_split_four_way hM0 hM1 hC₁ hC₂ hC₃ d1 d2 d3 h0'' h1'' h0' h1')
            · -- Case (b.III)!
              have hG_split : GraphEquiv G (parGraph (parGraph C B₀) (parGraph B₁ A)) :=
                ⟨(Classical.choice hG_eq).trans
                  ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
                    ((FinVertexLabeledGraph.Iso.parCongr (Classical.choice hB'_sp)
                      (FinVertexLabeledGraph.Iso.refl A)).trans
                      FinVertexLabeledGraph.Iso.parAssoc)).trans
                    FinVertexLabeledGraph.Iso.parAssoc.symm)⟩
              have hH'_split : GraphEquiv H' (parGraph (parGraph C B₀) (skeletonCompose Q N)) :=
                ⟨(Classical.choice hH'par).trans
                  ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
                    (Classical.choice hW_bIII)).trans FinVertexLabeledGraph.Iso.parAssoc.symm)⟩
              exact splitPrime_case_bIII hIH hApos hn P hPne hP M hM hG_split hlt hpH'
                hk Q hQne hQ N hN j₀ hH'_split hNj0 hQrem hFib hsz
        · -- `S_Z = ∅`: reduces to Case (a1)!
          have hSZ_empty : S_Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hSZ_ne
          have hSB'_ne : S_B'.Nonempty := by
            rcases hS with ⟨b, hb⟩
            have hb' := (hS_iff b).mp hb
            change (finSumFinEquiv.symm (eB b)).elim (· ∈ S_B') (· ∈ S_Z) at hb'
            rcases h : finSumFinEquiv.symm (eB b) with b' | z
            · rw [h] at hb'; exact ⟨b', hb'⟩
            · rw [h] at hb'; dsimp only [Sum.elim_inr] at hb'; rw [hSZ_empty] at hb'; exact hb'.elim
          let G' : Graph := parGraph C (contextPlug B' S_B' A)
          have hStepG' : SeqStep GS G' G := by
            have ePlug : GraphIso (contextPlug C ∅ (contextPlug B' S_B' A)) G' :=
              FinVertexLabeledGraph.Iso.plugEmptySet C (contextPlug B' S_B' A)
            have eOut : GraphIso (contextPlug C ∅ (parGraph B' A)) G :=
              (FinVertexLabeledGraph.Iso.plugEmptySet C (parGraph B' A)).trans
                (Classical.choice (graphEquiv_symm hG_eq))
            exact ⟨C, ∅, contextPlug B' S_B' A, parGraph B' A, ssdr, by rw [GS_eq]; simp,
              ⟨B', S_B', A, hSB'_ne, hApos, rfl, rfl⟩, ⟨ePlug.symm⟩, ⟨eOut.symm⟩⟩
          have hH'G' : GraphEquiv H' (parGraph G' Z) := by
            have eSwap : GraphIso (contextPlug (parGraph B' Z) S_par A)
                (parGraph (contextPlug B' S_B' A) Z) := by
              let S_sw : Set (Fin (parGraph Z B').card) :=
                {v | ∃ b' : Fin B'.card, finSumFinEquiv.symm v = .inr b' ∧ b' ∈ S_B'}
              have hS_sw : ∀ v : Fin (parGraph B' Z).card,
                  v ∈ S_par ↔ FinVertexLabeledGraph.Iso.parComm v ∈ S_sw := by
                intro v
                change (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z) ↔
                  ∃ b', FinVertexLabeledGraph.parIso Z B' (FinVertexLabeledGraph.Iso.parComm v) =
                    .inr b' ∧ b' ∈ S_B'
                rw [parIso_parComm_apply]
                rcases h : FinVertexLabeledGraph.parIso B' Z v with b' | z
                · have h' : finSumFinEquiv.symm v = .inl b' := h
                  rw [h']; simp
                · have h' : finSumFinEquiv.symm v = .inr z := h
                  rw [h']; simp [hSZ_empty]
              exact (FinVertexLabeledGraph.Iso.plugCongr FinVertexLabeledGraph.Iso.parComm
                (FinVertexLabeledGraph.Iso.refl A) hS_sw).trans
                ((parPlugRightIso Z B' S_B' A).symm.trans FinVertexLabeledGraph.Iso.parComm)
            exact ⟨(Classical.choice hH'par).trans
              ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C) eSwap).trans
                FinVertexLabeledGraph.Iso.parAssoc.symm)⟩
          have hsz' : graphSize (parGraph G' Z) = graphSize H' := (graphSize_eq_of_equiv hH'G').symm
          rcases (hIH _ hlt).1 hn P hPne hP M hM hsz' (proves_of_equiv hH'G' hpH') with
            ⟨C_o, R_o, K, dG', hK, hC⟩ | ⟨C_o, R_o, K_X, K_Y, i, dG', hX, hY, hC⟩
          · exact Or.inl ⟨C_o, R_o, K, dG'.trans hStepG'.to_derives, hK, hC⟩
          · exact Or.inr ⟨C_o, R_o, K_X, K_Y, i, dG'.trans hStepG'.to_derives, hX, hY, hC⟩
      · -- `Z` lies inside `A`: Case (c) via `ssdr_right_to_plug`!
        obtain ⟨G', R', dG', hPlug⟩ := ssdr_right_to_plug (C := C) (B := B) (A' := A') (Z := Z) hS
        have hG_eq : GraphEquiv G (parGraph C (parGraph B A')) :=
          ⟨(Classical.choice hG).trans (FinVertexLabeledGraph.Iso.parCongr
            (FinVertexLabeledGraph.Iso.refl C) (Classical.choice hBG_eq))⟩
        have hH'plug : GraphEquiv H' (contextPlug G' R' Z) :=
          ⟨(Classical.choice hH').trans
            ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
              (FinVertexLabeledGraph.Iso.plugCongr (FinVertexLabeledGraph.Iso.refl B) eA
                (fun _ ↦ Iff.rfl))).trans (Classical.choice hPlug))⟩
        exact case_c_finish hIH hn P hPne hP M hM hlt hpH'
          (derives_of_equiv_right dG' (graphEquiv_symm hG_eq)) hH'plug
    · -- `r = pdr`: `A₀ = bigTensGraph (fun i ↦ parGraph (N i) (M' i))`,
      -- `B₀ = parGraph (skeletonCompose Qᶜ N) (skeletonCompose Q M')`
      rcases hab with ⟨k, Q₀, M', N, hk4, hQ₀, hM', rfl, rfl⟩
      let Q : SimpleGraph (Fin k) := Q₀ᶜ
      have hk : 2 ≤ k := by omega
      have hQ : Q.IsPrimeGraph := isPrimeGraph_compl.mpr hQ₀
      have hQne : Q ≠ ⊥ := by
        intro hEq
        have hTop : Q₀ = ⊤ := by
          have := congrArg (fun g : SimpleGraph (Fin k) ↦ gᶜ) hEq
          simpa only [Q, compl_compl, compl_bot] using this
        subst hTop
        let M2 : Set (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hM2 : (⊤ : SimpleGraph (Fin k)).IsModule M2 := by
          intro w hw x y hx hy
          have hwx : w ≠ x := fun h ↦ hw (h ▸ hx)
          have hwy : w ≠ y := fun h ↦ hw (h ▸ hy)
          simp [hwx, hwy]
        rcases hQ₀ hM2 with hU | hSub
        · rcases (hU ▸ Set.mem_univ (⟨2, by omega⟩ : Fin k) : (⟨2, by omega⟩ : Fin k) ∈ M2) with
            h2 | h2
          · have := congrArg Fin.val h2; simp only at this; omega
          · have := congrArg Fin.val h2; simp only at this; omega
        · have := congrArg Fin.val (hSub (Or.inl rfl) (Or.inr rfl)); simp only at this; omega
      have eB0' : GraphIso (parGraph (skeletonCompose Qᶜ N) (skeletonCompose Q M'))
          (parGraph B_G Z) :=
        ((FinVertexLabeledGraph.Iso.parCongr
          (FinVertexLabeledGraph.Iso.ofEq (by dsimp only [Q]; rw [compl_compl]))
          (FinVertexLabeledGraph.Iso.refl _)).trans FinVertexLabeledGraph.Iso.parComm).trans eB0
      have hH'' : GraphEquiv H' (parGraph C (bigTensGraph fun i ↦ parGraph (N i) (M' i))) :=
        ⟨(Classical.choice hH').trans
          (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
            (FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl)
              (fun _ ↦ FinVertexLabeledGraph.Iso.parComm)))⟩
      rcases par_connected_subset_of_par_iso hZpos hZconn eB0' with
        ⟨X', eLeft, hBG_eq, _⟩ | ⟨X', eRight, hBG_eq, _⟩
      · -- `Z` lies inside `Qᶜ(N)`: Case (e) (or symmetric Case (d))!
        have hG_eq : GraphEquiv G (parGraph C (parGraph (skeletonCompose Q M') X')) :=
          ⟨(Classical.choice hG).trans (FinVertexLabeledGraph.Iso.parCongr
            (FinVertexLabeledGraph.Iso.refl C)
            ((Classical.choice hBG_eq).trans FinVertexLabeledGraph.Iso.parComm))⟩
        by_cases hHasEmpty : ∃ i₀ : Fin k, (N i₀).card = 0
        · -- Case (e) main branch: some `N i₀` is empty!
          rcases hHasEmpty with ⟨i₀, hi₀⟩
          let F : Fin k → Graph := fun i ↦ parGraph (N i) (M' i)
          have hF : ∀ i, 0 < (F i).card := fun i ↦ by
            change 0 < (N i).card + (M' i).card; have := hM' i; omega
          have hszH' : graphSize (parGraph C (bigTensGraph F)) = graphSize H' :=
            (graphSize_eq_of_equiv hH'').symm
          obtain ⟨C₁, R₁, K', dC, hK', hC₁⟩ := splitMultiTens_of_splitTens (sz := graphSize H')
            (fun sz' hle ↦ splitTens_of_splitPrime
              (hIH sz' (hle.elim (fun h ↦ h ▸ hlt) (fun h ↦ sizeLT_trans h hlt))).1)
            F hF hszH' (proves_of_equiv hH'' hpH')
          let KM : Fin k → Graph := fun i ↦ parGraph (K' i) (M' i)
          let KM_u := Function.update KM i₀ unitGraph
          have hProvesSub : Proves GS (parGraph (parGraph (skeletonCompose Q KM_u) X') Z) := by
            have h1 := proves_g_down_skip_empty Q N KM i₀
              (fun j _ ↦ by change 0 < (K' j).card + (M' j).card; have := hM' j; omega)
              (fun j _ ↦ OpenProves.of_iso
                (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                  ((FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                    (FinVertexLabeledGraph.Iso.refl _)).trans
                    FinVertexLabeledGraph.Iso.parAssoc))
                (hK' j))
            have eNu : GraphIso (skeletonCompose Qᶜ (Function.update N i₀ unitGraph))
                (skeletonCompose Qᶜ N) :=
              FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := Qᶜ)) (fun j ↦
                if hj : j = i₀ then by
                  subst hj
                  exact (FinVertexLabeledGraph.Iso.ofEq (Function.update_self j unitGraph N)).trans
                    (isoEmptyOfCardZero hi₀).symm
                else FinVertexLabeledGraph.Iso.ofEq (Function.update_of_ne hj unitGraph N))
            exact OpenProves.of_iso
              (FinVertexLabeledGraph.Iso.parComm.trans FinVertexLabeledGraph.Iso.parAssoc.symm)
              (OpenProves.of_iso
                (FinVertexLabeledGraph.Iso.parCongr (eNu.trans eLeft)
                  (FinVertexLabeledGraph.Iso.refl _)) h1)
          have hLtSub : SizeLT (graphSize (parGraph (parGraph (skeletonCompose Q KM_u) X') Z)) sz :=
            by
              rw [← hsz]; apply sizeLT_of_card_lt
              have hGc : G.card = C.card + ((skeletonCompose Q M').card + X'.card) := by
                rcases hG_eq with ⟨e⟩; exact e.card_eq
              have hCle := derives_GS_card_le dC
              change C₁.card + ∑ i : Fin k, (K' i).card ≤ C.card at hCle
              have hSumLt : (skeletonCompose Q KM_u).card <
                  (∑ i : Fin k, (K' i).card) + (skeletonCompose Q M').card := by
                change ∑ i : Fin k, (KM_u i).card <
                  (∑ i : Fin k, (K' i).card) + ∑ i : Fin k, (M' i).card
                rw [← Finset.sum_add_distrib]
                have hle : ∀ i ∈ Finset.univ, (KM_u i).card ≤ (K' i).card + (M' i).card :=
                  fun i _ ↦ by
                    dsimp only [KM_u, KM]
                    by_cases hi : i = i₀
                    · subst hi; rw [Function.update_self]; exact Nat.zero_le _
                    · rw [Function.update_of_ne hi]; exact le_rfl
                refine Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, ?_⟩
                dsimp only [KM_u]; rw [Function.update_self]
                change 0 < (K' i₀).card + (M' i₀).card; have := hM' i₀; omega
              change ((skeletonCompose Q KM_u).card + X'.card) + Z.card < G.card + Z.card; omega
          have h0 : Proves GS (parGraph (K' i₀) (M' i₀)) :=
            OpenProves.of_iso
              (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
                ((FinVertexLabeledGraph.Iso.parCongr (isoEmptyOfCardZero hi₀)
                  (FinVertexLabeledGraph.Iso.refl _)).trans
                  (FinVertexLabeledGraph.Iso.emptyPar _)))
              (hK' i₀)
          have eCC : GraphIso (skeletonCompose Qᶜᶜ KM_u) (skeletonCompose Q KM_u) :=
            FinVertexLabeledGraph.Iso.ofEq (by rw [compl_compl])
          have eCC_M' : GraphIso (skeletonCompose Qᶜᶜ M') (skeletonCompose Q M') :=
            FinVertexLabeledGraph.Iso.ofEq (by rw [compl_compl])
          rcases (hIH _ hLtSub).1 hn P hPne hP M hM rfl hProvesSub with
            ⟨C'', R'', K, dSub, hK, hC''⟩ | ⟨C'', R'', K_X, K_Y, i, dSub, hX, hY, hC''⟩
          · obtain ⟨C_o, R_o, dOut, hCo⟩ := derives_lift_pdr_e Qᶜ M' K' i₀ dC hC₁ hC'' h0
              (dSub.trans (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parCongr eCC.symm
                (FinVertexLabeledGraph.Iso.refl X'))))
            exact Or.inl ⟨C_o, R_o, K,
              derives_of_equiv_right
                (dOut.trans (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parCongr
                  (FinVertexLabeledGraph.Iso.refl C)
                  (FinVertexLabeledGraph.Iso.parCongr eCC_M' (FinVertexLabeledGraph.Iso.refl X')))))
                (graphEquiv_symm hG_eq),
              hK, hCo⟩
          · obtain ⟨C_o, R_o, dOut, hCo⟩ := derives_lift_pdr_e Qᶜ M' K' i₀ dC hC₁ hC'' h0
              (dSub.trans (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parCongr eCC.symm
                (FinVertexLabeledGraph.Iso.refl X'))))
            exact Or.inr ⟨C_o, R_o, K_X, K_Y, i,
              derives_of_equiv_right
                (dOut.trans (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parCongr
                  (FinVertexLabeledGraph.Iso.refl C)
                  (FinVertexLabeledGraph.Iso.parCongr eCC_M' (FinVertexLabeledGraph.Iso.refl X')))))
                (graphEquiv_symm hG_eq),
              hX, hY, hCo⟩
        · -- All `N i` are nonempty (`4 ≤ k`, so `Qᶜ` is prime & `≠ ⊥` and `Qᶜ(N)` is connected)!
          push Not at hHasEmpty
          have hNpos : ∀ i, 0 < (N i).card := fun i ↦ Nat.pos_of_ne_zero (hHasEmpty i)
          have hQc_prime : Qᶜ.IsPrimeGraph := isPrimeGraph_compl.mpr hQ
          have hQc_ne : Qᶜ ≠ ⊥ := by
            intro hEq
            have hTop : Q = ⊤ := by
              have := congrArg (fun g : SimpleGraph (Fin k) ↦ gᶜ) hEq
              simpa only [compl_compl, compl_bot] using this
            let M2 : Set (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
            have hM2 : Q.IsModule M2 := by
              rw [hTop]
              intro w hw x y hx hy
              have hwx : w ≠ x := fun h ↦ hw (h ▸ hx)
              have hwy : w ≠ y := fun h ↦ hw (h ▸ hy)
              simp [hwx, hwy]
            rcases hQ hM2 with hU | hSub
            · rcases (hU ▸ Set.mem_univ (⟨2, by omega⟩ : Fin k) :
                (⟨2, by omega⟩ : Fin k) ∈ M2) with h2 | h2
              · have := congrArg Fin.val h2; simp only at this; omega
              · have := congrArg Fin.val h2; simp only at this; omega
            · have := congrArg Fin.val (hSub (Or.inl rfl) (Or.inr rfl)); simp only at this; omega
          have hQc_conn : (skeletonCompose Qᶜ N).graph.Connected :=
            prime_compose_connected hk Qᶜ hQc_ne hQc_prime N hNpos
          have hX'0 : X'.card = 0 := by
            by_contra hne
            have : Nonempty (Fin (parGraph X' Z).card) :=
              ⟨⟨0, by change 0 < X'.card + Z.card; omega⟩⟩
            have hConn : (parGraph X' Z).graph.Connected :=
              ⟨fun u v ↦ by
                have hr := (hQc_conn (eLeft.symm u) (eLeft.symm v)).map eLeft.toSimpleGraphIso.toHom
                have hu : eLeft.toSimpleGraphIso.toHom (eLeft.symm u) = u :=
                  eLeft.apply_symm_apply u
                have hv : eLeft.toSimpleGraphIso.toHom (eLeft.symm v) = v :=
                  eLeft.apply_symm_apply v
                rw [hu, hv] at hr; exact hr⟩
            exact FinVertexLabeledGraph.par_not_connected (Nat.pos_of_ne_zero hne) hZpos hConn
          have eQcZ : GraphIso (skeletonCompose Qᶜ N) (skeletonCompose P M) :=
            eLeft.trans ((FinVertexLabeledGraph.Iso.parCongr (isoEmptyOfCardZero hX'0)
              (FinVertexLabeledGraph.Iso.refl Z)).trans (FinVertexLabeledGraph.Iso.emptyPar Z))
          obtain ⟨σ, hFib⟩ := (FinVertexLabeledGraph.unique_prime_compose_iso
            hk hQc_prime hNpos (FinVertexLabeledGraph.Iso.refl _)
            hn hP hM eQcZ).2 hk4
          let M'' : Fin n → Graph := fun j ↦ M' (σ.symm j)
          have hG_d : GraphEquiv G (parGraph C (skeletonCompose Pᶜ M'')) := by
            have eQ_Pc : GraphIso (skeletonCompose Q M') (skeletonCompose Pᶜ M'') := by
              let σ' : Q ≃g Pᶜ :=
                { toEquiv := σ.toEquiv
                  map_rel_iff' := fun {a b} ↦ by
                    change Pᶜ.Adj (σ a) (σ b) ↔ Q.Adj a b
                    have h1 : Qᶜ.Adj a b ↔ P.Adj (σ a) (σ b) := σ.map_rel_iff.symm
                    by_cases hab : a = b
                    · subst hab; simp
                    · have hne : σ a ≠ σ b := fun h ↦ hab (σ.injective h)
                      simp only [compl_adj, hab, hne, ne_eq, not_false_eq_true, true_and] at h1 ⊢
                      tauto }
              exact FinVertexLabeledGraph.Iso.composeCongr σ' (fun i ↦
                FinVertexLabeledGraph.Iso.ofEq (by
                  change M' i = M' (σ.symm (σ i)); rw [σ.symm_apply_apply]))
            exact ⟨(Classical.choice hG_eq).trans
              (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
                ((FinVertexLabeledGraph.Iso.parCongr eQ_Pc (isoEmptyOfCardZero hX'0)).trans
                  (FinVertexLabeledGraph.Iso.parEmpty _)))⟩
          have hH'_d : GraphEquiv H'
              (parGraph C (bigTensGraph fun j ↦ parGraph (M'' j) (M j))) := by
            have eTens := bigTensGraph_equiv_of_equiv σ.toEquiv
              (fun i ↦ parGraph (N i) (M' i))
              (fun j ↦ parGraph (M'' j) (M j))
              (fun i ↦ ⟨FinVertexLabeledGraph.Iso.parComm.trans
                (FinVertexLabeledGraph.Iso.parCongr
                  (FinVertexLabeledGraph.Iso.ofEq (by
                    change M' i = M' (σ.symm (σ i)); rw [σ.symm_apply_apply]))
                  (Classical.choice (hFib i)))⟩)
            exact ⟨(Classical.choice hH'').trans
              (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
                (Classical.choice eTens))⟩
          exact Or.inl (case_d_finish hIH hM hlt hpH' hG_d hH'_d)
      · -- `Z` lies inside `Q(M')`: Case (d)!
        have hQ_conn : (skeletonCompose Q M').graph.Connected :=
          prime_compose_connected hk Q hQne hQ M' hM'
        have hX'0 : X'.card = 0 := by
          by_contra hne
          have : Nonempty (Fin (parGraph X' Z).card) :=
            ⟨⟨0, by change 0 < X'.card + Z.card; omega⟩⟩
          have hConn : (parGraph X' Z).graph.Connected :=
            ⟨fun u v ↦ by
              have hr := (hQ_conn (eRight.symm u) (eRight.symm v)).map eRight.toSimpleGraphIso.toHom
              have hu : eRight.toSimpleGraphIso.toHom (eRight.symm u) = u :=
                eRight.apply_symm_apply u
              have hv : eRight.toSimpleGraphIso.toHom (eRight.symm v) = v :=
                eRight.apply_symm_apply v
              rw [hu, hv] at hr; exact hr⟩
          exact FinVertexLabeledGraph.par_not_connected (Nat.pos_of_ne_zero hne) hZpos hConn
        have eQZ : GraphIso (skeletonCompose Q M') (skeletonCompose P M) :=
          eRight.trans ((FinVertexLabeledGraph.Iso.parCongr (isoEmptyOfCardZero hX'0)
            (FinVertexLabeledGraph.Iso.refl Z)).trans (FinVertexLabeledGraph.Iso.emptyPar Z))
        obtain ⟨σ, hFib⟩ := (FinVertexLabeledGraph.unique_prime_compose_iso
          hk hQ hM' (FinVertexLabeledGraph.Iso.refl _)
          hn hP hM eQZ).2 hk4
        let N' : Fin n → Graph := fun j ↦ N (σ.symm j)
        have hG_d : GraphEquiv G (parGraph C (skeletonCompose Pᶜ N')) := by
          have eQc : GraphIso (skeletonCompose Qᶜ N) (skeletonCompose Pᶜ N') := by
            let σ' : Qᶜ ≃g Pᶜ :=
              { toEquiv := σ.toEquiv
                map_rel_iff' := fun {a b} ↦ by
                  change Pᶜ.Adj (σ a) (σ b) ↔ Qᶜ.Adj a b
                  by_cases hab : a = b
                  · subst hab; simp
                  · have hne : σ a ≠ σ b := fun h ↦ hab (σ.injective h)
                    simp only [compl_adj, hab, hne, ne_eq, not_false_eq_true, true_and,
                      σ.map_rel_iff] }
            exact FinVertexLabeledGraph.Iso.composeCongr σ' (fun i ↦
              FinVertexLabeledGraph.Iso.ofEq (by
                change N i = N (σ.symm (σ i)); rw [σ.symm_apply_apply]))
          exact ⟨(Classical.choice hG).trans
            (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
              ((Classical.choice hBG_eq).trans
                ((FinVertexLabeledGraph.Iso.parCongr eQc (isoEmptyOfCardZero hX'0)).trans
                  (FinVertexLabeledGraph.Iso.parEmpty _))))⟩
        have hH'_d : GraphEquiv H' (parGraph C (bigTensGraph fun j ↦ parGraph (N' j) (M j))) := by
          have eTens := bigTensGraph_equiv_of_equiv σ.toEquiv
            (fun i ↦ parGraph (N i) (M' i))
            (fun j ↦ parGraph (N' j) (M j))
            (fun i ↦ ⟨FinVertexLabeledGraph.Iso.parCongr
              (FinVertexLabeledGraph.Iso.ofEq (by
                change N i = N (σ.symm (σ i)); rw [σ.symm_apply_apply]))
              (Classical.choice (hFib i))⟩)
          exact ⟨(Classical.choice hH'').trans
            (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl C)
              (Classical.choice eTens))⟩
        exact Or.inl (case_d_finish hIH hM hlt hpH' hG_d hH'_d)

/-! ### 4. Simultaneous well-founded induction and the five Section 6 theorems -/

private theorem splitAll_of_wf : ∀ sz : ℕ × ℕ, SplitAllPred sz :=
  (WellFounded.prod_lex wellFounded_lt wellFounded_lt).fix fun sz hIH ↦
    have hPrime : SplitPrimePred sz := splitPrime_step hIH
    have hConRed : ConRedPred sz := conRed_step hPrime (fun sz' h ↦ (hIH sz' h).2.1)
    have hAtom : SplitAtomPred sz := splitAtom_step hIH
    ⟨hPrime, hConRed, hAtom⟩

/-- Splitting lemma for prime graphs (`lem:splitting:prime`, Lemma 6.3). -/
public theorem lem_splitting_prime {G : Graph} {n : ℕ} (hn : 2 ≤ n)
    (P : SimpleGraph (Fin n)) (hPne : P ≠ ⊥) (hP : P.IsPrimeGraph)
    (M : Fin n → Graph) (hM : ∀ i, 0 < (M i).card)
    (h : Proves GS (parGraph G (skeletonCompose P M))) :
    (∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C R (skeletonCompose Pᶜ K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (M i))) ∧
      Proves GS C) ∨
    (∃ (C : Graph) (R : Set (Fin C.card)) (K_X K_Y : Graph) (i : Fin n),
      Derives GS (contextPlug C R (parGraph K_X K_Y)) G ∧
      Proves GS (parGraph K_X (M i)) ∧
      Proves GS (parGraph K_Y (skeletonCompose P (Function.update M i unitGraph))) ∧
      Proves GS C) :=
  (splitAll_of_wf (graphSize (parGraph G (skeletonCompose P M)))).1 hn P hPne hP M hM rfl h

/-- Splitting lemma for tensor (`lem:splitting:tens`, Lemma 6.1). -/
public theorem lem_splitting_tens {G A B : Graph}
    (h : Proves GS (parGraph G (tensGraph A B))) :
    ∃ (C : Graph) (R : Set (Fin C.card)) (K_A K_B : Graph),
      Derives GS (contextPlug C R (parGraph K_A K_B)) G ∧
      Proves GS (parGraph K_A A) ∧
      Proves GS (parGraph K_B B) ∧
      Proves GS C :=
  splitTens_of_splitPrime (splitAll_of_wf (graphSize (parGraph G (tensGraph A B)))).1 rfl h

/-- Splitting lemma for `n`-ary tensor (`lem:splitting:multitens`, Lemma 6.9). -/
public theorem lem_splitting_multitens {G : Graph} {n : ℕ}
    (A : Fin n → Graph) (hA : ∀ i, 0 < (A i).card)
    (h : Proves GS (parGraph G (bigTensGraph A))) :
    ∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C R (bigParGraph K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (A i))) ∧
      Proves GS C :=
  splitMultiTens_of_splitTens (sz := graphSize (parGraph G (bigTensGraph A)))
    (fun sz' _ ↦ splitTens_of_splitPrime (splitAll_of_wf sz').1) A hA rfl h

/-- Atomic splitting lemma (`lem:splitting:atom`, Lemma 6.6). -/
public theorem lem_splitting_atom {G : Graph} {a : Atom}
    (h : Proves GS (parGraph G (atomGraph a))) :
    ∃ (C : Graph) (R : Set (Fin C.card)),
      Derives GS (contextPlug C R (atomGraph (atomDual a))) G ∧
      Proves GS C :=
  (splitAll_of_wf (graphSize (parGraph G (atomGraph a)))).2.2 rfl h

/-- Context reduction lemma (`lem:conred`, Lemma 6.7). -/
public theorem lem_conred {G A : Graph} {S : Set (Fin G.card)}
    (h : Proves GS (contextPlug G S A)) :
    ∃ (C : Graph) (R : Set (Fin C.card)) (K : Graph),
      (∀ X : Graph, Derives GS (contextPlug C R (parGraph K X)) (contextPlug G S X)) ∧
      Proves GS (parGraph K A) ∧
      Proves GS C :=
  (splitAll_of_wf (graphSize (contextPlug G S A))).2.1 rfl h

end

end Papers.arxiv_2012_01102
