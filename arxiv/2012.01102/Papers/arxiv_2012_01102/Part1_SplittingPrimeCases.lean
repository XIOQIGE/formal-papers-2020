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

public import Papers.arxiv_2012_01102.Part1_SplittingConRed

/-!
# Prime-Splitting Case Helpers for System `GS`

Helper lemmas for the prime-splitting inductive step (`splitPrime_step`) of Section 6 and
Appendix A of Acclavio, Horne, and Straßburger (2022), extracted so `Part1_Splitting.lean`
stays within module size limits.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. Shared derivation and graph-isomorphism helpers -/

public theorem splitPrime_lift_context {G G_sub C' : Graph} {R' : Set (Fin C'.card)}
    {n : ℕ} {P : SimpleGraph (Fin n)} {M : Fin n → Graph}
    (hC' : Proves GS C')
    (dLift : Derives GS (contextPlug C' R' G_sub) G)
    (hSub :
      (∃ (C'' : Graph) (R'' : Set (Fin C''.card)) (K : Fin n → Graph),
        Derives GS (contextPlug C'' R'' (skeletonCompose Pᶜ K)) G_sub ∧
        (∀ i, Proves GS (parGraph (K i) (M i))) ∧
        Proves GS C'') ∨
      (∃ (C'' : Graph) (R'' : Set (Fin C''.card)) (K_X K_Y : Graph) (i : Fin n),
        Derives GS (contextPlug C'' R'' (parGraph K_X K_Y)) G_sub ∧
        Proves GS (parGraph K_X (M i)) ∧
        Proves GS (parGraph K_Y (skeletonCompose P (Function.update M i unitGraph))) ∧
        Proves GS C'')) :
    (∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C R (skeletonCompose Pᶜ K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (M i))) ∧
      Proves GS C) ∨
    (∃ (C : Graph) (R : Set (Fin C.card)) (K_X K_Y : Graph) (i : Fin n),
      Derives GS (contextPlug C R (parGraph K_X K_Y)) G ∧
      Proves GS (parGraph K_X (M i)) ∧
      Proves GS (parGraph K_Y (skeletonCompose P (Function.update M i unitGraph))) ∧
      Proves GS C) := by
  rcases hSub with ⟨C'', R'', K, dSub, hK, hC''⟩ | ⟨C'', R'', K_X, K_Y, i, dSub, hX, hY, hC''⟩
  · obtain ⟨C, R, hC, hNest⟩ := context_nest (R' := R') (R'' := R'') hC' hC''
    exact Or.inl ⟨C, R, K,
      derives_of_equiv_left (hNest _) ((OpenDerives.plug C' R' dSub).trans dLift), hK, hC⟩
  · obtain ⟨C, R, hC, hNest⟩ := context_nest (R' := R') (R'' := R'') hC' hC''
    exact Or.inr ⟨C, R, K_X, K_Y, i,
      derives_of_equiv_left (hNest _) ((OpenDerives.plug C' R' dSub).trans dLift), hX, hY, hC⟩

public theorem tens_split_four_way {G C₁ C₂ C₃ K_X K_Y M₀'' M₀' M₁'' M₁' K₀'' K₁'' K₀' K₁' : Graph}
    {R₁ : Set (Fin C₁.card)} {R₂ : Set (Fin C₂.card)} {R₃ : Set (Fin C₃.card)}
    {M : Fin 2 → Graph}
    (hM0 : GraphEquiv (M 0) (tensGraph M₀'' M₀'))
    (hM1 : GraphEquiv (M 1) (tensGraph M₁'' M₁'))
    (hC₁ : Proves GS C₁) (hC₂ : Proves GS C₂) (hC₃ : Proves GS C₃)
    (d1 : Derives GS (contextPlug C₁ R₁ (parGraph K_X K_Y)) G)
    (d2 : Derives GS (contextPlug C₂ R₂ (parGraph K₀'' K₁'')) K_X)
    (d3 : Derives GS (contextPlug C₃ R₃ (parGraph K₀' K₁')) K_Y)
    (h0'' : Proves GS (parGraph K₀'' M₀'')) (h1'' : Proves GS (parGraph K₁'' M₁''))
    (h0' : Proves GS (parGraph K₀' M₀')) (h1' : Proves GS (parGraph K₁' M₁')) :
    ∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin 2 → Graph),
      Derives GS (contextPlug C R (skeletonCompose (⊤ : SimpleGraph (Fin 2))ᶜ K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (M i))) ∧
      Proves GS C := by
  obtain ⟨C₂₃, R₂₃, hC₂₃, hNest23⟩ := context_nest (R' := R₂) (R'' := R₃) hC₂ hC₃
  obtain ⟨C, R, hC, hNest1⟩ := context_nest (R' := R₁) (R'' := R₂₃) hC₁ hC₂₃
  let K : Fin 2 → Graph := ![parGraph K₀'' K₀', parGraph K₁'' K₁']
  refine ⟨C, R, K, ?_, ?_, hC⟩
  · have eTopC : GraphIso (skeletonCompose (⊤ : SimpleGraph (Fin 2))ᶜ K)
        (parGraph (parGraph K₀'' K₁'') (parGraph K₀' K₁')) := by
      let eBot : (⊤ : SimpleGraph (Fin 2))ᶜ ≃g (⊥ : SimpleGraph (Fin 2)) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by intro a b; simp }
      have e1 : GraphIso (skeletonCompose (⊤ : SimpleGraph (Fin 2))ᶜ K)
          (parGraph (K 0) (K 1)) :=
        (FinVertexLabeledGraph.Iso.composeCongr eBot
          (fun _ ↦ FinVertexLabeledGraph.Iso.refl _)).trans
          (FinVertexLabeledGraph.composeBotTwoIso K)
      have eSwap : GraphIso (parGraph (parGraph K₀'' K₀') (parGraph K₁'' K₁'))
          (parGraph (parGraph K₀'' K₁'') (parGraph K₀' K₁')) :=
        FinVertexLabeledGraph.Iso.parAssoc.trans
          ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K₀'')
            (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
              ((FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                (FinVertexLabeledGraph.Iso.refl K₁')).trans
                FinVertexLabeledGraph.Iso.parAssoc))).trans
            FinVertexLabeledGraph.Iso.parAssoc.symm)
      exact e1.trans eSwap
    have dInner : Derives GS (contextPlug C₂ R₂ (contextPlug C₃ R₃
        (parGraph (parGraph K₀'' K₁'') (parGraph K₀' K₁')))) (parGraph K_X K_Y) :=
      (OpenDerives.plug C₂ R₂
        ((derives_plug_par_left C₃ R₃ (parGraph K₀'' K₁'') (parGraph K₀' K₁')).trans
          (OpenDerives.par (OpenDerives.refl GS _) d3))).trans
        ((derives_plug_par_right C₂ R₂ (parGraph K₀'' K₁'') K_Y).trans
          (OpenDerives.par d2 (OpenDerives.refl GS K_Y)))
    have dMid : Derives GS (contextPlug C₁ R₁ (contextPlug C₂₃ R₂₃
        (skeletonCompose (⊤ : SimpleGraph (Fin 2))ᶜ K))) G :=
      (OpenDerives.plug C₁ R₁
        (derives_of_equiv_left (hNest23 _)
          ((OpenDerives.plug C₂ R₂ (OpenDerives.plug C₃ R₃ (OpenDerives.of_iso eTopC))).trans
            dInner))).trans d1
    exact derives_of_equiv_left (hNest1 _) dMid
  · intro i
    fin_cases i
    · exact proves_of_equiv
        ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
          (Classical.choice (graphEquiv_symm hM0))⟩
        (proves_par_tens_combine h0'' h0')
    · exact proves_of_equiv
        ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
          (Classical.choice (graphEquiv_symm hM1))⟩
        (proves_par_tens_combine h1'' h1')

public theorem case_d_finish {sz : ℕ × ℕ}
    (hIH : ∀ sz', SizeLT sz' sz → SplitAllPred sz')
    {G G' H' : Graph} {n : ℕ} {P : SimpleGraph (Fin n)} {M N : Fin n → Graph}
    (hM : ∀ i, 0 < (M i).card)
    (hlt : SizeLT (graphSize H') sz)
    (hpH' : Proves GS H')
    (hG : GraphEquiv G (parGraph G' (skeletonCompose Pᶜ N)))
    (hH' : GraphEquiv H' (parGraph G' (bigTensGraph fun i ↦ parGraph (N i) (M i)))) :
    ∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C R (skeletonCompose Pᶜ K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (M i))) ∧
      Proves GS C := by
  let F : Fin n → Graph := fun i ↦ parGraph (N i) (M i)
  have hF : ∀ i, 0 < (F i).card := fun i ↦ by
    change 0 < (N i).card + (M i).card; have := hM i; omega
  have hszF : graphSize (parGraph G' (bigTensGraph F)) = graphSize H' :=
    (graphSize_eq_of_equiv hH').symm
  obtain ⟨C, R, L, dG', hL, hC⟩ := splitMultiTens_of_splitTens (sz := graphSize H')
    (fun sz' hle ↦ splitTens_of_splitPrime
      (hIH sz' (hle.elim (fun h ↦ h ▸ hlt) (fun h ↦ sizeLT_trans h hlt))).1)
    F hF hszF (proves_of_equiv hH' hpH')
  refine ⟨C, R, fun i ↦ parGraph (L i) (N i), ?_, ?_, hC⟩
  · have d1 : Derives GS (skeletonCompose Pᶜ (fun i ↦ parGraph (L i) (N i)))
        (parGraph (bigParGraph L) (skeletonCompose Pᶜ N)) :=
      derives_compose_par Pᶜ L N
    have d2 : Derives GS (contextPlug C R (skeletonCompose Pᶜ (fun i ↦ parGraph (L i) (N i))))
        (parGraph G' (skeletonCompose Pᶜ N)) :=
      (OpenDerives.plug C R d1).trans
        ((derives_plug_par_right C R (bigParGraph L) (skeletonCompose Pᶜ N)).trans
          (OpenDerives.par dG' (OpenDerives.refl GS _)))
    exact derives_of_equiv_right d2 (graphEquiv_symm hG)
  · intro i
    exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm (hL i)

public theorem case_c_finish {sz : ℕ × ℕ}
    (hIH : ∀ sz', SizeLT sz' sz → SplitAllPred sz')
    {G G' H' : Graph} {R' : Set (Fin G'.card)}
    {n : ℕ} (hn : 2 ≤ n) (P : SimpleGraph (Fin n)) (hPne : P ≠ ⊥) (hP : P.IsPrimeGraph)
    (M : Fin n → Graph) (hM : ∀ i, 0 < (M i).card)
    (hlt : SizeLT (graphSize H') sz)
    (hpH' : Proves GS H')
    (dG' : Derives GS G' G)
    (hH' : GraphEquiv H' (contextPlug G' R' (skeletonCompose P M))) :
    (∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C R (skeletonCompose Pᶜ K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (M i))) ∧
      Proves GS C) ∨
    (∃ (C : Graph) (R : Set (Fin C.card)) (K_X K_Y : Graph) (i : Fin n),
      Derives GS (contextPlug C R (parGraph K_X K_Y)) G ∧
      Proves GS (parGraph K_X (M i)) ∧
      Proves GS (parGraph K_Y (skeletonCompose P (Function.update M i unitGraph))) ∧
      Proves GS C) := by
  let Z := skeletonCompose P M
  have hszPlug : graphSize (contextPlug G' R' Z) = graphSize H' :=
    (graphSize_eq_of_equiv hH').symm
  obtain ⟨C₁, R₁, K, dCR, hKZ, hC₁⟩ := (hIH _ hlt).2.1 hszPlug (proves_of_equiv hH' hpH')
  have hLtKZ : SizeLT (graphSize (parGraph K Z)) sz := by
    have h1 : GraphSizeLE (parGraph K Z) (contextPlug C₁ R₁ (parGraph K Z)) :=
      graphSizeLE_plug_right C₁ R₁ (parGraph K Z)
    have h2 : GraphSizeLE (contextPlug C₁ R₁ (parGraph K Z)) (contextPlug G' R' Z) :=
      derives_GS_graphSizeLE (dCR Z)
    have h3 : GraphSizeLE (parGraph K Z) H' :=
      (h1.trans h2).trans (graphSizeLE_of_equiv (graphEquiv_symm hH'))
    rcases h3 with h3lt | ⟨hcard, hce⟩
    · exact sizeLT_trans (sizeLT_of_card_lt h3lt) hlt
    · by_cases hlt' : (parGraph K Z).complEdgeCount < H'.complEdgeCount
      · exact sizeLT_trans (sizeLT_iff_graphSizeLT.mpr (Or.inr ⟨hcard, hlt'⟩)) hlt
      · have hEq : graphSize (parGraph K Z) = graphSize H' := by
          rw [graphSize_def, graphSize_def]
          exact Prod.ext hcard (by omega)
        rw [hEq]; exact hlt
  have hSub := (hIH _ hLtKZ).1 hn P hPne hP M hM rfl hKZ
  have dLift : Derives GS (contextPlug C₁ R₁ K) G := by
    have dUnit := dCR unitGraph
    have eL : GraphIso (contextPlug C₁ R₁ K) (contextPlug C₁ R₁ (parGraph K unitGraph)) :=
      FinVertexLabeledGraph.Iso.plugCongr (FinVertexLabeledGraph.Iso.refl C₁)
        (FinVertexLabeledGraph.Iso.parEmpty K).symm (fun _ ↦ Iff.rfl)
    have eR : GraphIso (contextPlug G' R' unitGraph) G' :=
      FinVertexLabeledGraph.Iso.plugEmpty G' R'
    exact (OpenDerives.of_iso eL).trans (dUnit.trans ((OpenDerives.of_iso eR).trans dG'))
  exact splitPrime_lift_context hC₁ dLift hSub

/-! ### 2. Structural classification for `ssdr` Case (b) -/

private theorem adj_fin_cast {G H : Graph} (h : G = H) (u v : Fin G.card) :
    H.graph.Adj (Fin.cast (congrArg Graph.card h) u) (Fin.cast (congrArg Graph.card h) v) ↔
    G.graph.Adj u v := by subst h; rfl

private theorem label_fin_cast {G H : Graph} (h : G = H) (u : Fin G.card) :
    H.label (Fin.cast (congrArg Graph.card h) u) = G.label u := by subst h; rfl

private theorem connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have hne : Nonempty W := ⟨e (hG.nonempty.some)⟩
  refine @SimpleGraph.Connected.mk _ H (fun u v ↦ ?_) hne
  rcases hG (e.symm u) (e.symm v) with ⟨p⟩
  have hwalk : ∀ {a b : V}, G.Walk a b → H.Reachable (e a) (e b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact ((e.map_rel_iff.mpr hadj).reachable).trans ih
  have h := hwalk p
  rwa [e.apply_symm_apply, e.apply_symm_apply] at h

private theorem prime_ne_bot_of_four_le_aux {k : ℕ} (hk : 4 ≤ k) {Q : SimpleGraph (Fin k)}
    (hQ : Q.IsPrimeGraph) : Q ≠ ⊥ := by
  intro hbot; subst hbot
  have hConn := hQ.connected_of_three_le (by simp; omega)
  rcases hConn ⟨0, by omega⟩ ⟨1, by omega⟩ with ⟨p⟩
  cases p with
  | cons hadj _ => exact hadj

private theorem gallai_of_connected {W : Graph} (hcard : 2 ≤ W.card) (hconn : W.graph.Connected) :
    ∃ (k : ℕ) (Q : SimpleGraph (Fin k)) (N : Fin k → Graph),
      2 ≤ k ∧ Q ≠ ⊥ ∧ Q.IsPrimeGraph ∧ (∀ j, 0 < (N j).card) ∧
      Nonempty (W.Iso (skeletonCompose Q N)) := by
  have hWpos : 0 < W.card := by omega
  rcases FinVertexLabeledGraph.exists_gallai_decomp (G := W) hWpos with
    h1 | ⟨G₁, G₂, h1, h2, _, _, ⟨e⟩⟩ | ⟨G₁, G₂, h1, h2, _, _, ⟨e⟩⟩ |
    ⟨k, Q, N, hk4, hQ, hN, ⟨e⟩⟩
  · change W.card = 1 at h1; omega
  · exfalso
    exact FinVertexLabeledGraph.par_not_connected h1 h2 (connected_of_iso e.toSimpleGraphIso hconn)
  · refine ⟨2, ⊤, ![G₁, G₂], le_rfl, ?_, ?_, fun j ↦ by fin_cases j <;> assumption,
      ⟨e.trans (FinVertexLabeledGraph.composeTopTwoIso ![G₁, G₂]).symm⟩⟩
    · intro hbot
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      rw [hbot] at hadj; exact hadj
    · exact isPrimeGraph_of_ncard_le_two (by simp)
  · exact ⟨k, Q, N, by omega, prime_ne_bot_of_four_le_aux hk4 hQ, hQ, fun j ↦ (hN j).1, ⟨e⟩⟩

public theorem prime_ssdr_left_classify {n : ℕ} {P : SimpleGraph (Fin n)} {M : Fin n → Graph}
    (hn : 2 ≤ n) (hPne : P ≠ ⊥) (hP : P.IsPrimeGraph) (hM : ∀ i, 0 < (M i).card)
    {B' A : Graph} (hApos : 0 < A.card)
    {S_B' : Set (Fin B'.card)} {S_Z : Set (Fin (skeletonCompose P M).card)}
    (hSZ_ne : S_Z.Nonempty) (hSZ_prop : S_Z ≠ Set.univ) :
    let Z := skeletonCompose P M
    let S_par : Set (Fin (parGraph B' Z).card) :=
      {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z)}
    let W := contextPlug (parGraph B' Z) S_par A
    (∃ (m : Fin n) (S_m : Set (Fin (M m).card)),
      GraphEquiv W
        (parGraph B' (skeletonCompose P (Function.update M m (contextPlug (M m) S_m A))))) ∨
    (∃ (h2 : n = 2), P = ⊤ ∧
      ∃ (M₀'' M₀' M₁'' M₁' : Graph) (S_U : Set (Fin (tensGraph M₀' M₁').card)),
        GraphEquiv (M ⟨0, by omega⟩) (tensGraph M₀'' M₀') ∧
        GraphEquiv (M ⟨1, by omega⟩) (tensGraph M₁'' M₁') ∧
        0 < (tensGraph M₀'' M₁'').card ∧
        0 < (tensGraph M₀' M₁').card ∧
        GraphEquiv W (parGraph B' (tensGraph (tensGraph M₀'' M₁'')
          (contextPlug (tensGraph M₀' M₁') S_U A)))) ∨
    (∃ (B₀ B₁ : Graph) (k : ℕ) (Q : SimpleGraph (Fin k)) (N : Fin k → Graph) (j₀ : Fin k),
      2 ≤ k ∧ Q ≠ ⊥ ∧ Q.IsPrimeGraph ∧ (∀ j, 0 < (N j).card) ∧
      GraphEquiv B' (parGraph B₀ B₁) ∧
      GraphEquiv W (parGraph B₀ (skeletonCompose Q N)) ∧
      GraphEquiv (N j₀) A ∧
      GraphEquiv (skeletonCompose Q (Function.update N j₀ unitGraph)) (parGraph B₁ Z) ∧
      ∀ ℓ : Fin k, ℓ ≠ j₀ →
        ∃ U_ℓ : Set (Fin (parGraph B₁ Z).card),
          IsModule (parGraph B₁ Z) U_ℓ ∧ U_ℓ.Nonempty ∧
          (∃ z : Fin Z.card, (FinVertexLabeledGraph.parIso B₁ Z).symm (.inr z) ∉ U_ℓ) ∧
          GraphEquiv ((parGraph B₁ Z).induce U_ℓ) (N ℓ) ∧
          GraphEquiv ((parGraph B₁ Z).induce U_ℓᶜ)
            (skeletonCompose Q (Function.update (Function.update N j₀ unitGraph) ℓ unitGraph)))
              := by
  classical
  let Z := skeletonCompose P M
  let S_par : Set (Fin (parGraph B' Z).card) :=
    {v | (finSumFinEquiv.symm v).elim (· ∈ S_B') (· ∈ S_Z)}
  let W := contextPlug (parGraph B' Z) S_par A
  have hZconn : Z.graph.Connected := prime_compose_connected hn P hPne hP M hM
  obtain ⟨B₀, B₁, S_B1, ⟨eB_split⟩, hB1_reach, ⟨eW_split⟩, hW1_conn⟩ :=
    prime_ssdr_left_split_B hZconn hApos (S_B' := S_B') hSZ_ne
  let S₁ : Set (Fin (parGraph B₁ Z).card) :=
    {v | (finSumFinEquiv.symm v).elim (· ∈ S_B1) (· ∈ S_Z)}
  let W₁ : Graph := contextPlug (parGraph B₁ Z) S₁ A
  let ePlug1 := FinVertexLabeledGraph.plugIso (parGraph B₁ Z) S₁ A
  let ePar1 := FinVertexLabeledGraph.parIso B₁ Z
  have hZcard2 : 2 ≤ Z.card := by
    change 2 ≤ ∑ i : Fin n, (M i).card
    have hle : ∑ _i : Fin n, 1 ≤ ∑ i : Fin n, (M i).card := Finset.sum_le_sum fun i _ ↦ hM i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    exact hn.trans hle
  have hW1_card : 2 ≤ W₁.card := by change 2 ≤ (B₁.card + Z.card) + A.card; omega
  obtain ⟨k, Q, N, hk, hQne, hQ, hN, ⟨eQ⟩⟩ := gallai_of_connected hW1_card hW1_conn
  let eQC := FinVertexLabeledGraph.composeIso Q N
  let V_A : Set (Fin W₁.card) := {w | ∃ a : Fin A.card, ePlug1 w = .inr a}
  have hVA_ne : V_A.Nonempty :=
    ⟨ePlug1.symm (.inr ⟨0, hApos⟩), ⟨0, hApos⟩, ePlug1.apply_symm_apply _⟩
  have hVA_mod : IsModule W₁ V_A := by
    rintro w hw x y ⟨ax, hax⟩ ⟨ay, hay⟩
    rcases hw' : ePlug1 w with v | aw
    · rw [← ePlug1.map_adj_iff, hw', hax, ← ePlug1.map_adj_iff, hw', hay]
      simp only [LabeledGraph.plug_adj_inl_inr]
    · exact absurd ⟨aw, hw'⟩ hw
  have hNotSZ : ∃ z₀ : Fin Z.card, z₀ ∉ S_Z := by
    by_contra hAll; push Not at hAll
    apply hSZ_prop; ext z; exact ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ hAll z⟩
  rcases hNotSZ with ⟨z₀, hz₀⟩
  have hVA_prop : V_A ≠ Set.univ := by
    intro hU
    have : ePlug1.symm (.inl (ePar1.symm (.inr z₀))) ∈ V_A := hU ▸ Set.mem_univ _
    rcases this with ⟨a, ha⟩
    rw [ePlug1.apply_symm_apply] at ha; cases ha
  -- `V_A` lies inside a single fiber `j₀` of `Q(N)`.
  have hVA_fib : ∃ j₀ : Fin k, ∀ w ∈ V_A, (eQC (eQ w)).1 = j₀ := by
    rcases prime_ne_bot_cases hk Q hQne hQ with ⟨rfl, rfl⟩ | hk4
    · refine ⟨(eQC (eQ (ePlug1.symm (.inl (ePar1.symm (.inr z₀)))))).1, fun w ⟨a, ha⟩ ↦ ?_⟩
      by_contra hne
      have hadj : W₁.graph.Adj (ePlug1.symm (.inl (ePar1.symm (.inr z₀)))) w := by
        rw [← eQ.map_adj_iff, ← eQC.map_adj_iff]
        rcases h1 : eQC (eQ (ePlug1.symm (.inl (ePar1.symm (.inr z₀))))) with ⟨i₁, u₁⟩
        rcases h2 : eQC (eQ w) with ⟨i₂, u₂⟩
        have hne' : i₁ ≠ i₂ := by
          intro heq; apply hne; rw [h1, h2]; exact heq.symm
        rw [LabeledGraph.compose_adj_mk_of_ne hne']
        exact hne'
      rw [← ePlug1.map_adj_iff, ePlug1.apply_symm_apply, ha] at hadj
      change (finSumFinEquiv.symm (ePar1.symm (.inr z₀))).elim (· ∈ S_B1) (· ∈ S_Z) at hadj
      have hInv : finSumFinEquiv.symm (ePar1.symm (.inr z₀)) = .inr z₀ :=
        ePar1.apply_symm_apply (.inr z₀)
      rw [hInv] at hadj; exact hz₀ hadj
    · let V_A' : Set (Fin (skeletonCompose Q N).card) := {v | eQ.symm v ∈ V_A}
      have hVA'_mod : IsModule (skeletonCompose Q N) V_A' := by
        intro w hw x y hx hy
        have h1 := hVA_mod hw hx hy
        rw [eQ.symm.map_adj_iff, eQ.symm.map_adj_iff] at h1; exact h1
      have hVA'_ne : V_A'.Nonempty := by
        rcases hVA_ne with ⟨w, hw⟩
        exact ⟨eQ w, by change eQ.symm (eQ w) ∈ V_A; rw [eQ.symm_apply_apply]; exact hw⟩
      have hVA'_prop : V_A' ≠ Set.univ := by
        intro hU; apply hVA_prop; ext w
        refine ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ ?_⟩
        have : eQ w ∈ V_A' := hU ▸ Set.mem_univ _
        change eQ.symm (eQ w) ∈ V_A at this
        rwa [eQ.symm_apply_apply] at this
      obtain ⟨j₀, hj₀⟩ := proper_module_subset_fiber hk4 Q hQ N hN V_A' hVA'_mod hVA'_ne hVA'_prop
      refine ⟨j₀, fun w hw ↦ hj₀ (eQ w) ?_⟩
      change eQ.symm (eQ w) ∈ V_A; rw [eQ.symm_apply_apply]; exact hw
  rcases hVA_fib with ⟨j₀, hj₀⟩
  let U_j0 : Set (Fin W₁.card) := {w | (eQC (eQ w)).1 = j₀}
  have hFibMod : ∀ ℓ : Fin k, IsModule W₁ {w | (eQC (eQ w)).1 = ℓ} := by
    intro ℓ w hw x y hx hy
    have hx' : (eQC (eQ x)).1 = ℓ := hx
    have hy' : (eQC (eQ y)).1 = ℓ := hy
    have hwx : (eQC (eQ w)).1 ≠ (eQC (eQ x)).1 := by rw [hx']; exact hw
    have hwy : (eQC (eQ w)).1 ≠ (eQC (eQ y)).1 := by rw [hy']; exact hw
    rw [← eQ.map_adj_iff, ← eQC.map_adj_iff, ← eQ.map_adj_iff, ← eQC.map_adj_iff]
    rcases hw1 : eQC (eQ w) with ⟨iw, uw⟩
    rcases hx1 : eQC (eQ x) with ⟨ix, ux⟩
    rcases hy1 : eQC (eQ y) with ⟨iy, uy⟩
    rw [hw1, hx1] at hwx; rw [hw1, hy1] at hwy
    rw [hx1] at hx'; rw [hy1] at hy'
    dsimp only at hwx hwy hx' hy'
    rw [LabeledGraph.compose_adj_mk_of_ne hwx, LabeledGraph.compose_adj_mk_of_ne hwy, hx', hy']
  have hUj0_mod : IsModule W₁ U_j0 := hFibMod j₀
  let U_BZ : Set (Fin (parGraph B₁ Z).card) := {v | (eQC (eQ (ePlug1.symm (.inl v)))).1 = j₀}
  have hUBZ_mod : IsModule (parGraph B₁ Z) U_BZ := by
    intro w hw x y hx hy
    have h1 := hUj0_mod hw hx hy
    rw [ePlug1.symm.map_adj_iff, ePlug1.symm.map_adj_iff] at h1
    exact h1
  -- `U_BZ` cannot contain all of `Z`.
  have hNotFullZ : ∃ z : Fin Z.card, ePar1.symm (.inr z) ∉ U_BZ := by
    by_contra hAll; push Not at hAll
    have hExistsOut : ∃ j₁ : Fin k, j₁ ≠ j₀ := by
      by_cases h0 : (⟨0, by omega⟩ : Fin k) = j₀
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        rw [← h0] at h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        omega
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hExistsOut with ⟨j₁, hj₁⟩
    let w_out : Fin W₁.card := eQ.symm (eQC.symm ⟨j₁, ⟨0, hN j₁⟩⟩)
    have hw_out : w_out ∉ U_j0 := by
      change (eQC (eQ w_out)).1 ≠ j₀
      dsimp only [w_out]; rw [eQ.apply_symm_apply, eQC.apply_symm_apply]; exact hj₁
    rcases hw : ePlug1 w_out with v | a
    · have hw' : w_out = ePlug1.symm (.inl v) := by rw [← hw, ePlug1.symm_apply_apply]
      rcases hv : ePar1 v with b | z
      · have hv' : v = ePar1.symm (.inl b) := by rw [← hv, ePar1.symm_apply_apply]
        rcases hB1_reach b with ⟨s, hs, ⟨p⟩⟩
        have hb_out : ePar1.symm (.inl b) ∉ U_BZ := fun h ↦ hw_out (by rw [hw', hv']; exact h)
        have hs_in : ePar1.symm (.inl s) ∈ U_BZ := by
          by_contra hs_out
          have ha_adj : W₁.graph.Adj (ePlug1.symm (.inl (ePar1.symm (.inl s))))
              (ePlug1.symm (.inr ⟨0, hApos⟩)) := by
            rw [ePlug1.symm.map_adj_iff]
            change (finSumFinEquiv.symm (ePar1.symm (.inl s))).elim (· ∈ S_B1) (· ∈ S_Z)
            have hInv : finSumFinEquiv.symm (ePar1.symm (.inl s)) = .inl s :=
              ePar1.apply_symm_apply (.inl s)
            rw [hInv]; exact hs
          have hz_in : ePlug1.symm (.inl (ePar1.symm (.inr z₀))) ∈ U_j0 := hAll z₀
          have ha_in : ePlug1.symm (.inr ⟨0, hApos⟩) ∈ U_j0 :=
            hj₀ _ ⟨⟨0, hApos⟩, ePlug1.apply_symm_apply _⟩
          have hz_adj := (hUj0_mod hs_out ha_in hz_in).mp ha_adj
          rw [ePlug1.symm.map_adj_iff] at hz_adj
          change (parGraph B₁ Z).graph.Adj (ePar1.symm (.inl s)) (ePar1.symm (.inr z₀)) at hz_adj
          rw [ePar1.symm.map_adj_iff] at hz_adj
          exact LabeledGraph.not_par_adj_inl_inr _ _ _ _ hz_adj
        have hEdge : ∀ {x y : Fin B₁.card}, B₁.graph.Walk x y →
            ePar1.symm (.inl x) ∉ U_BZ → ePar1.symm (.inl y) ∈ U_BZ →
            ∃ b₁ b₂ : Fin B₁.card,
              ePar1.symm (.inl b₁) ∉ U_BZ ∧ ePar1.symm (.inl b₂) ∈ U_BZ ∧ B₁.graph.Adj b₁ b₂ := by
          intro x y q
          induction q with
          | nil => intro hx hy; exact absurd hy hx
          | @cons x y z hxy _ ih =>
            intro hx hz
            by_cases hy : ePar1.symm (.inl y) ∈ U_BZ
            · exact ⟨x, y, hx, hy, hxy⟩
            · exact ih hy hz
        rcases hEdge p hb_out hs_in with ⟨b₁, b₂, hb₁, hb₂, h12⟩
        have hadjPar : (parGraph B₁ Z).graph.Adj (ePar1.symm (.inl b₁)) (ePar1.symm (.inl b₂)) := by
          rw [ePar1.symm.map_adj_iff]; exact h12
        have hadjZ := (hUBZ_mod hb₁ hb₂ (hAll z₀)).mp hadjPar
        rw [ePar1.symm.map_adj_iff] at hadjZ
        exact LabeledGraph.not_par_adj_inl_inr _ _ _ _ hadjZ
      · have hv' : v = ePar1.symm (.inr z) := by rw [← hv, ePar1.symm_apply_apply]
        exact hw_out (by rw [hw', hv']; exact hAll z)
    · exact hw_out (hj₀ w_out ⟨a, hw⟩)
  by_cases hUBZ_ne : U_BZ.Nonempty
  · -- Subcase `U_BZ.Nonempty`: forces `U_BZ ⊆ Z` and `B₁.card = 0`, giving (b.I) or (b.II)!
    rcases hSZ_ne with ⟨z₁, hz₁⟩
    have hUBZ_sub_Z : ∀ v ∈ U_BZ, ∃ z : Fin Z.card, ePar1 v = .inr z := by
      intro v hv
      rcases hv' : ePar1 v with b | z
      · exfalso
        have hv_eq : v = ePar1.symm (.inl b) := by rw [← hv', ePar1.symm_apply_apply]
        by_cases hz1_in : ePar1.symm (.inr z₁) ∈ U_BZ
        · rcases hNotFullZ with ⟨z₂, hz₂⟩
          obtain ⟨p⟩ := hZconn z₁ z₂
          have hEdge : ∀ {x y : Fin Z.card}, Z.graph.Walk x y →
              ePar1.symm (.inr x) ∈ U_BZ → ePar1.symm (.inr y) ∉ U_BZ →
              ∃ za zb : Fin Z.card,
                ePar1.symm (.inr za) ∈ U_BZ ∧ ePar1.symm (.inr zb) ∉ U_BZ ∧ Z.graph.Adj za zb := by
            intro x y q
            induction q with
            | nil => intro hx hy; exact absurd hx hy
            | @cons x y z hxy _ ih =>
              intro hx hz
              by_cases hy : ePar1.symm (.inr y) ∈ U_BZ
              · exact ih hy hz
              · exact ⟨x, y, hx, hy, hxy⟩
          rcases hEdge p hz1_in hz₂ with ⟨za, zb, hza, hzb, hadj⟩
          have hadjPar : (parGraph B₁ Z).graph.Adj (ePar1.symm (.inr zb)) (ePar1.symm (.inr za)) :=
            by rw [ePar1.symm.map_adj_iff]; exact hadj.symm
          have hadjV := (hUBZ_mod hzb hza hv).mp hadjPar
          rw [hv_eq, ePar1.symm.map_adj_iff] at hadjV
          exact LabeledGraph.not_par_adj_inr_inl _ _ _ _ hadjV
        · have ha_adj : W₁.graph.Adj (ePlug1.symm (.inl (ePar1.symm (.inr z₁))))
              (ePlug1.symm (.inr ⟨0, hApos⟩)) := by
            rw [ePlug1.symm.map_adj_iff]
            change (finSumFinEquiv.symm (ePar1.symm (.inr z₁))).elim (· ∈ S_B1) (· ∈ S_Z)
            have hInv : finSumFinEquiv.symm (ePar1.symm (.inr z₁)) = .inr z₁ :=
              ePar1.apply_symm_apply (.inr z₁)
            rw [hInv]; exact hz₁
          have ha_in : ePlug1.symm (.inr ⟨0, hApos⟩) ∈ U_j0 :=
            hj₀ _ ⟨⟨0, hApos⟩, ePlug1.apply_symm_apply _⟩
          have hadjV := (hUj0_mod hz1_in ha_in hv).mp ha_adj
          rw [ePlug1.symm.map_adj_iff] at hadjV
          change (parGraph B₁ Z).graph.Adj (ePar1.symm (.inr z₁)) v at hadjV
          rw [hv_eq, ePar1.symm.map_adj_iff] at hadjV
          exact LabeledGraph.not_par_adj_inr_inl _ _ _ _ hadjV
      · exact ⟨z, rfl⟩
    have hB1_zero : B₁.card = 0 := by
      by_contra hne
      have hbPos : 0 < B₁.card := Nat.pos_of_ne_zero hne
      rcases hB1_reach ⟨0, hbPos⟩ with ⟨s, hs, _⟩
      have hs_out : ePar1.symm (.inl s) ∉ U_BZ := fun h ↦ by
        rcases hUBZ_sub_Z _ h with ⟨z, hz⟩
        rw [ePar1.apply_symm_apply] at hz; cases hz
      rcases hUBZ_ne with ⟨u, hu⟩
      rcases hUBZ_sub_Z u hu with ⟨z_u, hzu⟩
      have hu_eq : u = ePar1.symm (.inr z_u) := by rw [← hzu, ePar1.symm_apply_apply]
      have ha_adj : W₁.graph.Adj (ePlug1.symm (.inl (ePar1.symm (.inl s))))
          (ePlug1.symm (.inr ⟨0, hApos⟩)) := by
        rw [ePlug1.symm.map_adj_iff]
        change (finSumFinEquiv.symm (ePar1.symm (.inl s))).elim (· ∈ S_B1) (· ∈ S_Z)
        have hInv : finSumFinEquiv.symm (ePar1.symm (.inl s)) = .inl s :=
          ePar1.apply_symm_apply (.inl s)
        rw [hInv]; exact hs
      have ha_in : ePlug1.symm (.inr ⟨0, hApos⟩) ∈ U_j0 :=
        hj₀ _ ⟨⟨0, hApos⟩, ePlug1.apply_symm_apply _⟩
      have hadjU := (hUj0_mod hs_out ha_in hu).mp ha_adj
      rw [ePlug1.symm.map_adj_iff] at hadjU
      change (parGraph B₁ Z).graph.Adj (ePar1.symm (.inl s)) u at hadjU
      rw [hu_eq, ePar1.symm.map_adj_iff] at hadjU
      exact LabeledGraph.not_par_adj_inl_inr _ _ _ _ hadjU
    have eB1_unit : GraphIso B₁ unitGraph := isoEmptyOfCardZero hB1_zero
    have eB0_B' : GraphIso B₀ B' :=
      (FinVertexLabeledGraph.Iso.parEmpty B₀).symm.trans
        ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl B₀)
          eB1_unit.symm).trans eB_split.symm)
    have eW1_ZA : GraphIso W₁ (contextPlug Z S_Z A) := by
      let fPZ : Fin (parGraph B₁ Z).card → Fin Z.card := fun v ↦
        match ePar1 v with
        | .inl b => Fin.elim0 (finCongr hB1_zero b)
        | .inr z => z
      let gPZ : Fin Z.card → Fin (parGraph B₁ Z).card := fun z ↦ ePar1.symm (.inr z)
      have hLPZ : Function.LeftInverse gPZ fPZ := fun v ↦ by
        dsimp only [fPZ, gPZ]
        rcases hv : ePar1 v with b | z
        · exact Fin.elim0 (finCongr hB1_zero b)
        · rw [← hv, ePar1.symm_apply_apply]
      have hRPZ : Function.RightInverse gPZ fPZ := fun z ↦ by
        dsimp only [fPZ, gPZ]; rw [ePar1.apply_symm_apply]
      let ePZ : GraphIso (parGraph B₁ Z) Z :=
        LabeledGraph.Iso.ofEquiv ⟨fPZ, gPZ, hLPZ, hRPZ⟩
          (fun {u v} ↦ by
            change Z.graph.Adj (fPZ u) (fPZ v) ↔ (parGraph B₁ Z).graph.Adj u v
            dsimp only [fPZ]
            rcases hu : ePar1 u with b | zu
            · exact Fin.elim0 (finCongr hB1_zero b)
            rcases hv : ePar1 v with b | zv
            · exact Fin.elim0 (finCongr hB1_zero b)
            rw [← ePar1.map_adj_iff, hu, hv]; rfl)
          (fun u ↦ by
            change Z.label (fPZ u) = (parGraph B₁ Z).label u
            dsimp only [fPZ]
            rcases hu : ePar1 u with b | zu
            · exact Fin.elim0 (finCongr hB1_zero b)
            have hl := ePar1.map_label' u
            rw [hu] at hl; exact hl)
      refine FinVertexLabeledGraph.Iso.plugCongr ePZ (FinVertexLabeledGraph.Iso.refl A) (fun v ↦ ?_)
      change (finSumFinEquiv.symm v).elim (· ∈ S_B1) (· ∈ S_Z) ↔ fPZ v ∈ S_Z
      dsimp only [fPZ]
      rcases hv : ePar1 v with b | z
      · exact Fin.elim0 (finCongr hB1_zero b)
      · have hv' : finSumFinEquiv.symm v = .inr z := hv
        rw [hv']; rfl
    have eW_B'ZA : GraphIso W (parGraph B' (contextPlug Z S_Z A)) :=
      eW_split.trans (FinVertexLabeledGraph.Iso.parCongr eB0_B' eW1_ZA)
    let U_Z : Set (Fin Z.card) := {z | ePar1.symm (.inr z) ∈ U_BZ}
    have hUZ_ne : U_Z.Nonempty := by
      rcases hUBZ_ne with ⟨v, hv⟩
      rcases hUBZ_sub_Z v hv with ⟨z, hz⟩
      exact ⟨z, by change ePar1.symm (.inr z) ∈ U_BZ; rw [← hz, ePar1.symm_apply_apply]; exact hv⟩
    have hUZ_prop : U_Z ≠ Set.univ := by
      intro hU; rcases hNotFullZ with ⟨z, hz⟩
      exact hz (by change z ∈ U_Z; rw [hU]; exact Set.mem_univ z)
    have hUZ_mod : IsModule Z U_Z := by
      intro w hw x y hx hy
      have h1 := hUBZ_mod hw hx hy
      rw [ePar1.symm.map_adj_iff, ePar1.symm.map_adj_iff] at h1; exact h1
    have hSZ_out : ∀ z ∉ U_Z, ∀ u ∈ U_Z, z ∈ S_Z ↔ Z.graph.Adj z u := by
      intro z hz u hu
      have hz_out : ePlug1.symm (.inl (ePar1.symm (.inr z))) ∉ U_j0 := hz
      have ha_in : ePlug1.symm (.inr ⟨0, hApos⟩) ∈ U_j0 :=
        hj₀ _ ⟨⟨0, hApos⟩, ePlug1.apply_symm_apply _⟩
      have hu_in : ePlug1.symm (.inl (ePar1.symm (.inr u))) ∈ U_j0 := hu
      have h1 := hUj0_mod hz_out ha_in hu_in
      rw [ePlug1.symm.map_adj_iff, ePlug1.symm.map_adj_iff] at h1
      have hL : (contextPlug (parGraph B₁ Z) S₁ A).toLabeledGraph.graph.Adj
          (ePlug1.symm (.inl (ePar1.symm (.inr z)))) (ePlug1.symm (.inr ⟨0, hApos⟩)) ↔
          z ∈ S_Z := by
        rw [ePlug1.symm.map_adj_iff]
        change (finSumFinEquiv.symm (ePar1.symm (.inr z))).elim (· ∈ S_B1) (· ∈ S_Z) ↔ z ∈ S_Z
        have hInv : finSumFinEquiv.symm (ePar1.symm (.inr z)) = .inr z :=
          ePar1.apply_symm_apply (.inr z)
        rw [hInv]; rfl
      have hR : (parGraph B₁ Z).graph.Adj (ePar1.symm (.inr z)) (ePar1.symm (.inr u)) ↔
          Z.graph.Adj z u := ePar1.symm.map_adj_iff
      have h1' : ((parGraph B₁ Z).toLabeledGraph.plug S₁ A.toLabeledGraph).graph.Adj
          (.inl (ePar1.symm (.inr z))) (.inr ⟨0, hApos⟩) ↔
          (parGraph B₁ Z).graph.Adj (ePar1.symm (.inr z)) (ePar1.symm (.inr u)) := h1
      rw [← ePlug1.symm.map_adj_iff] at h1'
      exact hL.symm.trans (h1'.trans hR)
    rcases prime_ssdr_left_nonempty_module hn hPne hP hM hUZ_mod hUZ_ne hUZ_prop hSZ_out with
      ⟨m, S_m, ⟨eZA⟩⟩ | ⟨rfl, rfl, M₀'', M₀', M₁'', M₁', S_U, hM0, hM1, hOut, hIn, ⟨eZA⟩⟩
    · exact Or.inl ⟨m, S_m, ⟨eW_B'ZA.trans
        (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl B') eZA)⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, M₀'', M₀', M₁'', M₁', S_U, hM0, hM1, hOut, hIn,
        ⟨eW_B'ZA.trans
          (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl B') eZA)⟩⟩)
  · -- Subcase `U_BZ = ∅`: `U_j0 = V_A`, giving Case (b.III)!
    right; right
    have hUBZ_empty : ∀ v : Fin (parGraph B₁ Z).card,
        (eQC (eQ (ePlug1.symm (.inl v)))).1 ≠ j₀ := fun v hv ↦ hUBZ_ne ⟨v, hv⟩
    have hUj0_eq_VA : ∀ w : Fin W₁.card, (eQC (eQ w)).1 = j₀ ↔ ∃ a : Fin A.card, ePlug1 w = .inr a
        := by
      intro w
      constructor
      · intro hw
        rcases h : ePlug1 w with v | a
        · exfalso
          have hw' : w = ePlug1.symm (.inl v) := by rw [← h, ePlug1.symm_apply_apply]
          rw [hw'] at hw; exact hUBZ_empty v hw
        · exact ⟨a, rfl⟩
      · exact hj₀ w
    -- `N j₀ ≃ A` directly via `eQC ∘ eQ ∘ ePlug1.symm ∘ Sum.inr`.
    have eNj0_A : GraphEquiv (N j₀) A := by
      let f : Fin (N j₀).card → Fin A.card := fun u ↦
        match h : ePlug1 (eQ.symm (eQC.symm ⟨j₀, u⟩)) with
        | .inr a => a
        | .inl v => False.elim (by
            have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨j₀, u⟩)))).1 = j₀ := by
              rw [eQ.apply_symm_apply, eQC.apply_symm_apply]
            have h2 : eQ.symm (eQC.symm ⟨j₀, u⟩) = ePlug1.symm (.inl v) := by
              rw [← h, ePlug1.symm_apply_apply]
            rw [h2] at h1; exact hUBZ_empty v h1)
      let g : Fin A.card → Fin (N j₀).card := fun a ↦
        have h1 : (eQC (eQ (ePlug1.symm (.inr a)))).1 = j₀ :=
          hj₀ _ ⟨a, ePlug1.apply_symm_apply _⟩
        Fin.cast (congrArg (fun j ↦ (N j).card) h1) (eQC (eQ (ePlug1.symm (.inr a)))).2
      have hf_eq : ∀ u : Fin (N j₀).card,
          ePlug1 (eQ.symm (eQC.symm ⟨j₀, u⟩)) = .inr (f u) := by
        intro u; dsimp only [f]
        split
        · rename_i a ha; exact ha
        · rename_i v hv
          exfalso
          have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨j₀, u⟩)))).1 = j₀ := by
            rw [eQ.apply_symm_apply, eQC.apply_symm_apply]
          have h2 : eQ.symm (eQC.symm ⟨j₀, u⟩) = ePlug1.symm (.inl v) := by
            rw [← hv, ePlug1.symm_apply_apply]
          rw [h2] at h1; exact hUBZ_empty v h1
      have hg_eq : ∀ a : Fin A.card,
          eQC (eQ (ePlug1.symm (.inr a))) = ⟨j₀, g a⟩ := by
        intro a
        have h1 : (eQC (eQ (ePlug1.symm (.inr a)))).1 = j₀ :=
          hj₀ _ ⟨a, ePlug1.apply_symm_apply _⟩
        refine Sigma.ext h1 ((Fin.heq_ext_iff (by rw [h1])).mpr ?_)
        simp only [g, Fin.val_cast]
      have hL : Function.LeftInverse g f := fun u ↦ by
        have h1 : ePlug1.symm (.inr (f u)) = eQ.symm (eQC.symm ⟨j₀, u⟩) := by
          rw [← hf_eq u, ePlug1.symm_apply_apply]
        have h2 := hg_eq (f u)
        rw [h1, eQ.apply_symm_apply, eQC.apply_symm_apply] at h2
        exact (Sigma.mk.inj_iff.mp h2).2 |> eq_of_heq |>.symm
      have hR : Function.RightInverse g f := fun a ↦ by
        have h1 := hf_eq (g a)
        rw [← hg_eq a, eQC.symm_apply_apply, eQ.symm_apply_apply, ePlug1.apply_symm_apply] at h1
        exact (Sum.inr.inj h1).symm
      refine ⟨LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩ (fun {u v} ↦ ?_) (fun u ↦ ?_)⟩
      · have hu : eQ.symm (eQC.symm ⟨j₀, u⟩) = ePlug1.symm (.inr (f u)) := by
          rw [← hf_eq u, ePlug1.symm_apply_apply]
        have hv : eQ.symm (eQC.symm ⟨j₀, v⟩) = ePlug1.symm (.inr (f v)) := by
          rw [← hf_eq v, ePlug1.symm_apply_apply]
        change A.graph.Adj (f u) (f v) ↔ (N j₀).graph.Adj u v
        have h1 : A.graph.Adj (f u) (f v) ↔
            W₁.graph.Adj (ePlug1.symm (.inr (f u))) (ePlug1.symm (.inr (f v))) :=
          (ePlug1.symm.map_adj_iff (u := .inr (f u)) (v := .inr (f v))).symm
        rw [h1, ← hu, ← hv, eQ.symm.map_adj_iff, eQC.symm.map_adj_iff]
        exact LabeledGraph.compose_adj_mk_same
      · have hu : eQ.symm (eQC.symm ⟨j₀, u⟩) = ePlug1.symm (.inr (f u)) := by
          rw [← hf_eq u, ePlug1.symm_apply_apply]
        have h1 := ePlug1.symm.map_label' (.inr (f u))
        have h2 := (eQC.symm.trans eQ.symm).map_label' ⟨j₀, u⟩
        change A.label (f u) = (N j₀).label u
        change W₁.label (ePlug1.symm (.inr (f u))) = A.label (f u) at h1
        change W₁.label (eQ.symm (eQC.symm ⟨j₀, u⟩)) = (N j₀).label u at h2
        rw [← h1, ← hu, h2]
    -- `Q(N[j₀ := ◦]) ≃ parGraph B₁ Z` directly via `ePlug1 ∘ eQ.symm ∘ eQC.symm`.
    let N_rem := Function.update N j₀ unitGraph
    let eQCr := FinVertexLabeledGraph.composeIso Q N_rem
    have hQrem : GraphEquiv (skeletonCompose Q N_rem) (parGraph B₁ Z) := by
      let f : (Σ j : Fin k, Fin (N_rem j).card) → Fin (parGraph B₁ Z).card := fun ⟨j, u⟩ ↦
        if hj : j = j₀ then
          Fin.elim0 (Fin.cast (congrArg Graph.card
            (show N_rem j = unitGraph by rw [hj]; exact Function.update_self j₀ _ N)) u)
        else
          let u' : Fin (N j).card :=
            Fin.cast (congrArg Graph.card (Function.update_of_ne hj unitGraph N)) u
          match h : ePlug1 (eQ.symm (eQC.symm ⟨j, u'⟩)) with
          | .inl v => v
          | .inr a => False.elim (by
              have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨j, u'⟩)))).1 = j₀ :=
                hj₀ _ ⟨a, h⟩
              rw [eQ.apply_symm_apply, eQC.apply_symm_apply] at h1
              exact hj h1)
      let g : Fin (parGraph B₁ Z).card → (Σ j : Fin k, Fin (N_rem j).card) := fun v ↦
        let p := eQC (eQ (ePlug1.symm (.inl v)))
        ⟨p.1, Fin.cast (congrArg Graph.card
          (Function.update_of_ne (hUBZ_empty v) unitGraph N).symm) p.2⟩
      have hf_eq : ∀ (j : Fin k) (hj : j ≠ j₀) (u : Fin (N_rem j).card),
          ePlug1 (eQ.symm (eQC.symm
            ⟨j, Fin.cast (congrArg Graph.card (Function.update_of_ne hj unitGraph N)) u⟩)) =
          .inl (f ⟨j, u⟩) := by
        intro j hj u; dsimp only [f]; simp only [hj, dite_false]
        split
        · rename_i v hv; exact hv
        · rename_i a ha
          exfalso
          have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨j, _⟩)))).1 = j₀ := hj₀ _ ⟨a, ha⟩
          rw [eQ.apply_symm_apply, eQC.apply_symm_apply] at h1; exact hj h1
      have hL : Function.LeftInverse g f := by
        rintro ⟨j, u⟩
        by_cases hj : j = j₀
        · exact Fin.elim0 (Fin.cast (congrArg Graph.card
            (show N_rem j = unitGraph by rw [hj]; exact Function.update_self j₀ _ N)) u)
        · have h1 := hf_eq j hj u
          have h2 : ePlug1.symm (.inl (f ⟨j, u⟩)) = eQ.symm (eQC.symm
              ⟨j, Fin.cast (congrArg Graph.card (Function.update_of_ne hj unitGraph N)) u⟩) := by
            rw [← h1, ePlug1.symm_apply_apply]
          have h3 : eQC (eQ (ePlug1.symm (.inl (f ⟨j, u⟩)))) =
              ⟨j, Fin.cast (congrArg Graph.card (Function.update_of_ne hj unitGraph N)) u⟩ := by
            rw [h2, eQ.apply_symm_apply, eQC.apply_symm_apply]
          have hfst : (g (f ⟨j, u⟩)).1 = j := congrArg Sigma.fst h3
          refine Sigma.ext hfst ((Fin.heq_ext_iff (by rw [hfst])).mpr ?_)
          dsimp only [g]
          simp only [Fin.val_cast]
          have h4 := congrArg (fun p : (i : Fin k) × Fin (N i).card ↦ p.2.1) h3
          simpa only [Fin.val_cast] using h4
      have hR : Function.RightInverse g f := fun v ↦ by
        dsimp only [g]
        have hj : (eQC (eQ (ePlug1.symm (.inl v)))).1 ≠ j₀ := hUBZ_empty v
        have h1 := hf_eq _ hj (Fin.cast (congrArg Graph.card
          (Function.update_of_ne hj unitGraph N).symm) (eQC (eQ (ePlug1.symm (.inl v)))).2)
        simp only [Fin.cast_cast, Fin.cast_eq_self, Sigma.eta, eQC.symm_apply_apply,
          eQ.symm_apply_apply, ePlug1.apply_symm_apply] at h1
        exact (Sum.inl.inj h1).symm
      refine ⟨eQCr.trans (LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩ (fun {x y} ↦ ?_) (fun x ↦ ?_))⟩
      · rcases x with ⟨j₁, u₁⟩; rcases y with ⟨j₂, u₂⟩
        by_cases h1 : j₁ = j₀
        · exact Fin.elim0 (Fin.cast (congrArg Graph.card
            (show N_rem j₁ = unitGraph by rw [h1]; exact Function.update_self j₀ _ N)) u₁)
        by_cases h2 : j₂ = j₀
        · exact Fin.elim0 (Fin.cast (congrArg Graph.card
            (show N_rem j₂ = unitGraph by rw [h2]; exact Function.update_self j₀ _ N)) u₂)
        let u₁' := Fin.cast (congrArg Graph.card (Function.update_of_ne h1 unitGraph N)) u₁
        let u₂' := Fin.cast (congrArg Graph.card (Function.update_of_ne h2 unitGraph N)) u₂
        have hx : ePlug1.symm (.inl (f ⟨j₁, u₁⟩)) = eQ.symm (eQC.symm ⟨j₁, u₁'⟩) := by
          rw [← hf_eq j₁ h1 u₁, ePlug1.symm_apply_apply]
        have hy : ePlug1.symm (.inl (f ⟨j₂, u₂⟩)) = eQ.symm (eQC.symm ⟨j₂, u₂'⟩) := by
          rw [← hf_eq j₂ h2 u₂, ePlug1.symm_apply_apply]
        change (parGraph B₁ Z).graph.Adj (f ⟨j₁, u₁⟩) (f ⟨j₂, u₂⟩) ↔
          (LabeledGraph.compose Q (fun j ↦ (N_rem j).toLabeledGraph)).graph.Adj ⟨j₁, u₁⟩ ⟨j₂, u₂⟩
        have hadj : (parGraph B₁ Z).graph.Adj (f ⟨j₁, u₁⟩) (f ⟨j₂, u₂⟩) ↔
            W₁.graph.Adj (ePlug1.symm (.inl (f ⟨j₁, u₁⟩))) (ePlug1.symm (.inl (f ⟨j₂, u₂⟩))) :=
          (ePlug1.symm.map_adj_iff (u := .inl (f ⟨j₁, u₁⟩)) (v := .inl (f ⟨j₂, u₂⟩))).symm
        rw [hadj, hx, hy, eQ.symm.map_adj_iff, eQC.symm.map_adj_iff]
        rcases eq_or_ne j₁ j₂ with rfl | hne
        · rw [LabeledGraph.compose_adj_mk_same, LabeledGraph.compose_adj_mk_same]
          exact adj_fin_cast (Function.update_of_ne h1 unitGraph N) u₁ u₂
        · rw [LabeledGraph.compose_adj_mk_of_ne hne, LabeledGraph.compose_adj_mk_of_ne hne]
      · rcases x with ⟨j, u⟩
        by_cases h1 : j = j₀
        · exact Fin.elim0 (Fin.cast (congrArg Graph.card
            (show N_rem j = unitGraph by rw [h1]; exact Function.update_self j₀ _ N)) u)
        let u' := Fin.cast (congrArg Graph.card (Function.update_of_ne h1 unitGraph N)) u
        have hx : ePlug1.symm (.inl (f ⟨j, u⟩)) = eQ.symm (eQC.symm ⟨j, u'⟩) := by
          rw [← hf_eq j h1 u, ePlug1.symm_apply_apply]
        have hl1 := ePlug1.symm.map_label' (.inl (f ⟨j, u⟩))
        have hl2 := (eQC.symm.trans eQ.symm).map_label' ⟨j, u'⟩
        change (parGraph B₁ Z).label (f ⟨j, u⟩) = (N_rem j).label u
        change W₁.label (ePlug1.symm (.inl (f ⟨j, u⟩))) = (parGraph B₁ Z).label (f ⟨j, u⟩) at hl1
        change W₁.label (eQ.symm (eQC.symm ⟨j, u'⟩)) = (N j).label u' at hl2
        rw [← hl1, hx, hl2]
        exact label_fin_cast (Function.update_of_ne h1 unitGraph N) u
    refine ⟨B₀, B₁, k, Q, N, j₀, hk, hQne, hQ, hN, ⟨eB_split⟩,
      ⟨eW_split.trans (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl B₀) eQ)⟩,
      eNj0_A, hQrem, ?_⟩
    intro ℓ hℓ
    let U_ℓ : Set (Fin (parGraph B₁ Z).card) := {v | (eQC (eQ (ePlug1.symm (.inl v)))).1 = ℓ}
    have hUℓ_mod : IsModule (parGraph B₁ Z) U_ℓ := by
      intro w hw x y hx hy
      have h1 := hFibMod ℓ hw hx hy
      rw [ePlug1.symm.map_adj_iff, ePlug1.symm.map_adj_iff] at h1; exact h1
    have hUℓ_ne : U_ℓ.Nonempty := by
      let wℓ : Fin W₁.card := eQ.symm (eQC.symm ⟨ℓ, ⟨0, hN ℓ⟩⟩)
      rcases h : ePlug1 wℓ with v | a
      · refine ⟨v, ?_⟩
        have hv : ePlug1.symm (.inl v) = wℓ := by rw [← h, ePlug1.symm_apply_apply]
        change (eQC (eQ (ePlug1.symm (.inl v)))).1 = ℓ
        rw [hv]; dsimp only [wℓ]; rw [eQ.apply_symm_apply, eQC.apply_symm_apply]
      · exfalso
        have h1 : (eQC (eQ wℓ)).1 = j₀ := hj₀ wℓ ⟨a, h⟩
        dsimp only [wℓ] at h1; rw [eQ.apply_symm_apply, eQC.apply_symm_apply] at h1
        exact hℓ h1
    have hUℓ_notFullZ : ∃ z : Fin Z.card, ePar1.symm (.inr z) ∉ U_ℓ := by
      by_contra hAll; push Not at hAll
      rcases hSZ_ne with ⟨z₁, hz₁⟩
      have h1 : ePar1.symm (.inr z₁) ∈ U_ℓ := hAll z₁
      have h0 : ePar1.symm (.inr z₀) ∈ U_ℓ := hAll z₀
      have ha_out : (eQC (eQ (ePlug1.symm (.inr ⟨0, hApos⟩)))).1 ≠ ℓ := by
        rw [hj₀ _ ⟨⟨0, hApos⟩, ePlug1.apply_symm_apply _⟩]; exact Ne.symm hℓ
      have hAdj1 : W₁.graph.Adj (ePlug1.symm (.inr ⟨0, hApos⟩))
          (ePlug1.symm (.inl (ePar1.symm (.inr z₁)))) := by
        rw [ePlug1.symm.map_adj_iff]
        change (finSumFinEquiv.symm (ePar1.symm (.inr z₁))).elim (· ∈ S_B1) (· ∈ S_Z)
        have hInv : finSumFinEquiv.symm (ePar1.symm (.inr z₁)) = .inr z₁ :=
          ePar1.apply_symm_apply (.inr z₁)
        rw [hInv]; exact hz₁
      have hAdj0 : W₁.graph.Adj (ePlug1.symm (.inr ⟨0, hApos⟩))
          (ePlug1.symm (.inl (ePar1.symm (.inr z₀)))) :=
        (hFibMod ℓ ha_out h1 h0).mp hAdj1
      rw [ePlug1.symm.map_adj_iff] at hAdj0
      change (finSumFinEquiv.symm (ePar1.symm (.inr z₀))).elim (· ∈ S_B1) (· ∈ S_Z) at hAdj0
      have hInv : finSumFinEquiv.symm (ePar1.symm (.inr z₀)) = .inr z₀ :=
        ePar1.apply_symm_apply (.inr z₀)
      rw [hInv] at hAdj0; exact hz₀ hAdj0
    have hUℓ_iso : GraphEquiv ((parGraph B₁ Z).induce U_ℓ) (N ℓ) := by
      let eI := FinVertexLabeledGraph.induceIso (parGraph B₁ Z) U_ℓ
      let f : {v : Fin (parGraph B₁ Z).card // v ∈ U_ℓ} → Fin (N ℓ).card := fun v ↦
        Fin.cast (congrArg (fun j ↦ (N j).card) v.2) (eQC (eQ (ePlug1.symm (.inl v.1)))).2
      let g : Fin (N ℓ).card → {v : Fin (parGraph B₁ Z).card // v ∈ U_ℓ} := fun u ↦
        match h : ePlug1 (eQ.symm (eQC.symm ⟨ℓ, u⟩)) with
        | .inl v => ⟨v, by
            have hv : ePlug1.symm (.inl v) = eQ.symm (eQC.symm ⟨ℓ, u⟩) := by
              rw [← h, ePlug1.symm_apply_apply]
            change (eQC (eQ (ePlug1.symm (.inl v)))).1 = ℓ
            rw [hv, eQ.apply_symm_apply, eQC.apply_symm_apply]⟩
        | .inr a => False.elim (by
            have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨ℓ, u⟩)))).1 = j₀ := hj₀ _ ⟨a, h⟩
            rw [eQ.apply_symm_apply, eQC.apply_symm_apply] at h1; exact hℓ h1)
      have hf_eq : ∀ v : {v // v ∈ U_ℓ}, eQC (eQ (ePlug1.symm (.inl v.1))) = ⟨ℓ, f v⟩ := fun v ↦ by
        apply Sigma.ext v.2
        refine (Fin.heq_ext_iff (by rw [v.2])).mpr ?_
        simp only [f, Fin.val_cast]
      have hg_eq : ∀ u : Fin (N ℓ).card,
          ePlug1.symm (.inl (g u).1) = eQ.symm (eQC.symm ⟨ℓ, u⟩) := fun u ↦ by
        dsimp only [g]
        split
        · rename_i v hv; rw [← hv, ePlug1.symm_apply_apply]
        · rename_i a ha
          exfalso
          have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨ℓ, u⟩)))).1 = j₀ := hj₀ _ ⟨a, ha⟩
          rw [eQ.apply_symm_apply, eQC.apply_symm_apply] at h1; exact hℓ h1
      have hL : Function.LeftInverse g f := fun v ↦ by
        apply Subtype.ext
        have h1 := hg_eq (f v)
        rw [← hf_eq v, eQC.symm_apply_apply, eQ.symm_apply_apply] at h1
        exact Sum.inl.inj (ePlug1.symm.injective h1)
      have hR : Function.RightInverse g f := fun u ↦ by
        have h1 := hf_eq (g u)
        rw [hg_eq u, eQ.apply_symm_apply, eQC.apply_symm_apply] at h1
        exact (Sigma.mk.inj_iff.mp h1).2 |> eq_of_heq |>.symm
      refine ⟨eI.trans (LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩ (fun {u v} ↦ ?_) (fun u ↦ ?_))⟩
      · change (N ℓ).graph.Adj (f u) (f v) ↔ (parGraph B₁ Z).graph.Adj u.1 v.1
        have h1 : (parGraph B₁ Z).graph.Adj u.1 v.1 ↔
            W₁.graph.Adj (ePlug1.symm (.inl u.1)) (ePlug1.symm (.inl v.1)) :=
          (ePlug1.symm.map_adj_iff (u := .inl u.1) (v := .inl v.1)).symm
        rw [h1, ← eQ.map_adj_iff, ← eQC.map_adj_iff, hf_eq u, hf_eq v,
          LabeledGraph.compose_adj_mk_same]
      · change (N ℓ).label (f u) = (parGraph B₁ Z).label u.1
        have hl1 := ePlug1.symm.map_label' (.inl u.1)
        have hl2 := (LabeledGraph.Iso.trans eQ eQC).map_label' (ePlug1.symm (.inl u.1))
        change W₁.label (ePlug1.symm (.inl u.1)) = (parGraph B₁ Z).label u.1 at hl1
        change (LabeledGraph.compose Q (fun j ↦ (N j).toLabeledGraph)).label
          (eQC (eQ (ePlug1.symm (.inl u.1)))) = W₁.label (ePlug1.symm (.inl u.1)) at hl2
        rw [← hl1, ← hl2, hf_eq u]; rfl
    have hUℓc_iso : GraphEquiv ((parGraph B₁ Z).induce U_ℓᶜ)
        (skeletonCompose Q (Function.update N_rem ℓ unitGraph)) := by
      let N_rem2 := Function.update N_rem ℓ unitGraph
      let eI := FinVertexLabeledGraph.induceIso (parGraph B₁ Z) U_ℓᶜ
      let eQCr2 := FinVertexLabeledGraph.composeIso Q N_rem2
      have hN2_ne : ∀ {j : Fin k}, j ≠ j₀ → j ≠ ℓ → N_rem2 j = N j := fun hj0 hjℓ ↦ by
        dsimp only [N_rem2, N_rem]
        rw [Function.update_of_ne hjℓ, Function.update_of_ne hj0]
      let f : {v : Fin (parGraph B₁ Z).card // v ∈ U_ℓᶜ} → (Σ j : Fin k, Fin (N_rem2 j).card) :=
        fun v ↦
          let p := eQC (eQ (ePlug1.symm (.inl v.1)))
          ⟨p.1, Fin.cast (congrArg Graph.card (hN2_ne (hUBZ_empty v.1) v.2).symm) p.2⟩
      let g : (Σ j : Fin k, Fin (N_rem2 j).card) → {v : Fin (parGraph B₁ Z).card // v ∈ U_ℓᶜ} :=
        fun ⟨j, u⟩ ↦
          if hj0 : j = j₀ then
            Fin.elim0 (Fin.cast (congrArg Graph.card (show N_rem2 j = unitGraph by
              subst hj0; dsimp only [N_rem2, N_rem]
              rw [Function.update_of_ne (Ne.symm hℓ), Function.update_self])) u)
          else if hjℓ : j = ℓ then
            Fin.elim0 (Fin.cast (congrArg Graph.card (show N_rem2 j = unitGraph by
              subst hjℓ; exact Function.update_self _ _ _)) u)
          else
            let u' : Fin (N j).card := Fin.cast (congrArg Graph.card (hN2_ne hj0 hjℓ)) u
            match h : ePlug1 (eQ.symm (eQC.symm ⟨j, u'⟩)) with
            | .inl v => ⟨v, by
                have hv : ePlug1.symm (.inl v) = eQ.symm (eQC.symm ⟨j, u'⟩) := by
                  rw [← h, ePlug1.symm_apply_apply]
                change (eQC (eQ (ePlug1.symm (.inl v)))).1 ≠ ℓ
                rw [hv, eQ.apply_symm_apply, eQC.apply_symm_apply]; exact hjℓ⟩
            | .inr a => False.elim (by
                have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨j, u'⟩)))).1 = j₀ := hj₀ _ ⟨a, h⟩
                rw [eQ.apply_symm_apply, eQC.apply_symm_apply] at h1; exact hj0 h1)
      have hg_eq : ∀ (j : Fin k) (hj0 : j ≠ j₀) (hjℓ : j ≠ ℓ) (u : Fin (N_rem2 j).card),
          ePlug1.symm (.inl (g ⟨j, u⟩).1) =
            eQ.symm (eQC.symm ⟨j, Fin.cast (congrArg Graph.card (hN2_ne hj0 hjℓ)) u⟩) := by
        intro j hj0 hjℓ u; dsimp only [g]; simp only [hj0, hjℓ, dite_false]
        split
        · rename_i v hv; rw [← hv, ePlug1.symm_apply_apply]
        · rename_i a ha
          exfalso
          have h1 : (eQC (eQ (eQ.symm (eQC.symm ⟨j, _⟩)))).1 = j₀ := hj₀ _ ⟨a, ha⟩
          rw [eQ.apply_symm_apply, eQC.apply_symm_apply] at h1; exact hj0 h1
      have hL : Function.LeftInverse g f := fun v ↦ by
        apply Subtype.ext
        have h1 := hg_eq _ (hUBZ_empty v.1) v.2 (f v).2
        dsimp only [f] at h1
        simp only [Fin.cast_cast, Fin.cast_eq_self, Sigma.eta, eQC.symm_apply_apply,
          eQ.symm_apply_apply] at h1
        exact Sum.inl.inj (ePlug1.symm.injective h1)
      have hR : Function.RightInverse g f := by
        rintro ⟨j, u⟩
        by_cases hj0 : j = j₀
        · exact Fin.elim0 (Fin.cast (congrArg Graph.card (show N_rem2 j = unitGraph by
            subst hj0; dsimp only [N_rem2, N_rem]
            rw [Function.update_of_ne (Ne.symm hℓ), Function.update_self])) u)
        by_cases hjℓ : j = ℓ
        · exact Fin.elim0 (Fin.cast (congrArg Graph.card (show N_rem2 j = unitGraph by
            subst hjℓ; exact Function.update_self _ _ _)) u)
        have h3 : eQC (eQ (ePlug1.symm (.inl (g ⟨j, u⟩).1))) =
            ⟨j, Fin.cast (congrArg Graph.card (hN2_ne hj0 hjℓ)) u⟩ := by
          rw [hg_eq j hj0 hjℓ u, eQ.apply_symm_apply, eQC.apply_symm_apply]
        have hfst : (f (g ⟨j, u⟩)).1 = j := congrArg Sigma.fst h3
        refine Sigma.ext hfst ((Fin.heq_ext_iff (by rw [hfst])).mpr ?_)
        dsimp only [f]
        simp only [Fin.val_cast]
        have h4 := congrArg (fun p : (i : Fin k) × Fin (N i).card ↦ p.2.1) h3
        simpa only [Fin.val_cast] using h4
      refine ⟨eI.trans ((LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
        (fun {u v} ↦ ?_) (fun u ↦ ?_)).trans eQCr2.symm)⟩
      · change (LabeledGraph.compose Q (fun j ↦ (N_rem2 j).toLabeledGraph)).graph.Adj (f u) (f v) ↔
          (parGraph B₁ Z).graph.Adj u.1 v.1
        have h1 : (parGraph B₁ Z).graph.Adj u.1 v.1 ↔
            W₁.graph.Adj (ePlug1.symm (.inl u.1)) (ePlug1.symm (.inl v.1)) :=
          (ePlug1.symm.map_adj_iff (u := .inl u.1) (v := .inl v.1)).symm
        rw [h1, ← eQ.map_adj_iff, ← eQC.map_adj_iff]
        have hComposeAdj : ∀ (p q : Σ j : Fin k, Fin (N j).card)
            (hp : N_rem2 p.1 = N p.1) (hq : N_rem2 q.1 = N q.1),
            (LabeledGraph.compose Q (fun j ↦ (N_rem2 j).toLabeledGraph)).graph.Adj
              ⟨p.1, Fin.cast (congrArg Graph.card hp.symm) p.2⟩
              ⟨q.1, Fin.cast (congrArg Graph.card hq.symm) q.2⟩ ↔
            (LabeledGraph.compose Q (fun j ↦ (N j).toLabeledGraph)).graph.Adj p q := by
          rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ hp hq
          rcases eq_or_ne j₁ j₂ with rfl | hne
          · rw [LabeledGraph.compose_adj_mk_same, LabeledGraph.compose_adj_mk_same]
            exact adj_fin_cast hp.symm u₁ u₂
          · rw [LabeledGraph.compose_adj_mk_of_ne hne, LabeledGraph.compose_adj_mk_of_ne hne]
        exact hComposeAdj (eQC (eQ (ePlug1.symm (.inl u.1)))) (eQC (eQ (ePlug1.symm (.inl v.1))))
          (hN2_ne (hUBZ_empty u.1) u.2) (hN2_ne (hUBZ_empty v.1) v.2)
      · change (LabeledGraph.compose Q (fun j ↦ (N_rem2 j).toLabeledGraph)).label (f u) =
          (parGraph B₁ Z).label u.1
        have hl1 := ePlug1.symm.map_label' (.inl u.1)
        have hl2 := (LabeledGraph.Iso.trans eQ eQC).map_label' (ePlug1.symm (.inl u.1))
        change W₁.label (ePlug1.symm (.inl u.1)) = (parGraph B₁ Z).label u.1 at hl1
        change (LabeledGraph.compose Q (fun j ↦ (N j).toLabeledGraph)).label
          (eQC (eQ (ePlug1.symm (.inl u.1)))) = W₁.label (ePlug1.symm (.inl u.1)) at hl2
        rw [← hl1, ← hl2]
        let pu := eQC (eQ (ePlug1.symm (.inl u.1)))
        change (N_rem2 pu.1).label (Fin.cast (congrArg Graph.card
            (hN2_ne (hUBZ_empty u.1) u.2).symm) pu.2) = (N pu.1).label pu.2
        exact label_fin_cast (hN2_ne (hUBZ_empty u.1) u.2).symm pu.2
    exact ⟨U_ℓ, hUℓ_mod, hUℓ_ne, hUℓ_notFullZ, hUℓ_iso, hUℓc_iso⟩

end

end Papers.arxiv_2012_01102
