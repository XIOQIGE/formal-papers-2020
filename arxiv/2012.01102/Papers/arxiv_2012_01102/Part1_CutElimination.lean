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

public import Papers.arxiv_2012_01102.Part1_Splitting
public import Papers.arxiv_2012_01102.Part1_Inversion
public import Papers.arxiv_2012_01102.Part1_Examples

/-!
# Cut Elimination, Admissibility of the Up-Fragment, and Consequences (§5 & §7)

Faithful formalization of Section 7 (elimination of the up-fragment `ai↑`, `ss↑`, `p↑`, general
admissibility `cor:adm`, and admissibility of the unconstrained general rules `g↓` and `g↑`) and
Section 5 consequences (cut admissibility `thm:cut`, equivalence of `GS`, `GS+`, and `SGS`,
deduction theorem `cor:deduction`, congruence in contexts `cor:context`, transitivity of `⊸` in
`GS`, consistency `cor:consistency`, and unprovability of the negative examples in Sections 1
and 4) of Acclavio, Horne, and Straßburger (2022), *An Analytic Propositional Proof System on
Graphs*.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### Private derivation and graph-isomorphism helpers -/

private theorem card_eq_of_iso {G H : Graph} (e : GraphIso G H) : G.card = H.card := by
  simpa using Fintype.card_congr e.toEquiv

private theorem card_eq_of_equiv {G H : Graph} (h : GraphEquiv G H) : G.card = H.card := by
  rcases h with ⟨e⟩
  exact card_eq_of_iso e

private theorem dual_atomGraph (a : Atom) :
    dualGraph (atomGraph a) = atomGraph (atomDual a) := by
  change FinVertexLabeledGraph.mk 1
      ((FinVertexLabeledGraph.single a).toLabeledGraph.dual atomDual) =
    FinVertexLabeledGraph.mk 1 (FinVertexLabeledGraph.single (atomDual a)).toLabeledGraph
  congr 1
  change LabeledGraph.mk (FinVertexLabeledGraph.single a).graphᶜ (fun _ ↦ atomDual a) =
    LabeledGraph.mk (FinVertexLabeledGraph.single (atomDual a)).graph (fun _ ↦ atomDual a)
  congr 1
  ext u v
  have h1 : (FinVertexLabeledGraph.single a).card = 1 := rfl
  have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
  subst huv
  exact ⟨fun h ↦ ((FinVertexLabeledGraph.single a).graphᶜ.irrefl h).elim,
    fun h ↦ ((FinVertexLabeledGraph.single (atomDual a)).graph.irrefl h).elim⟩

private def plugZeroCardIso {C X : Graph} {R : Set (Fin C.card)} (hC0 : C.card = 0) :
    GraphIso (contextPlug C R X) X :=
  let eC := isoEmptyOfCardZero hC0
  (FinVertexLabeledGraph.Iso.plugCongr eC (FinVertexLabeledGraph.Iso.refl X)
    (fun v ↦ Fin.elim0 (eC v))).trans
    ((FinVertexLabeledGraph.Iso.plugEmptySet unitGraph X).trans
      (FinVertexLabeledGraph.Iso.emptyPar X))

private theorem proves_plug_of_proves {C X : Graph} {R : Set (Fin C.card)}
    (hC : Proves GS C) (hX : Proves GS X) : Proves GS (contextPlug C R X) :=
  hC.trans
    ((OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugEmpty C R).symm).trans
      (OpenDerives.plug C R hX))

private theorem proves_tens_of_proves {A B : Graph} (hA : Proves GS A) (hB : Proves GS B) :
    Proves GS (tensGraph A B) :=
  (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm).trans
    (OpenDerives.tens hA hB)

private theorem switch_GS (A B C : Graph) :
    Derives GS (tensGraph (parGraph A B) C) (parGraph A (tensGraph B C)) :=
  lem_switch_of_ssdr (RuleDerivable.of_mem (by simp [GS_eq])) _ _ (swir_iff.mpr ⟨A, B, C, rfl, rfl⟩)

private theorem switch_par_tens_GS (X₁ Y₁ X₂ Y₂ : Graph) :
    Derives GS (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph (parGraph X₁ X₂) (tensGraph Y₁ Y₂)) :=
  (switch_GS X₁ Y₁ (parGraph X₂ Y₂)).trans
    ((OpenDerives.par (OpenDerives.refl _ _)
      ((OpenDerives.of_iso FinVertexLabeledGraph.Iso.tensComm).trans (switch_GS X₂ Y₂ Y₁))).trans
      (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
        (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
          FinVertexLabeledGraph.Iso.tensComm))))

private def bigPar_update_iso {n : ℕ} (F : Fin n → Graph) (i : Fin n) (X : Graph) :
    GraphIso (bigParGraph (Function.update F i X))
      (parGraph (bigParGraph (Function.update F i unitGraph)) X) := by
  have hR : ({v : Fin (bigParGraph (Function.update F i unitGraph)).card |
      (⊥ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 i} : Set _) = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, SimpleGraph.bot_adj, Set.mem_empty_iff_false]
  have e1 : GraphIso (bigParGraph (Function.update F i X))
      (contextPlug (bigParGraph (Function.update F i unitGraph))
        {v | (⊥ : SimpleGraph (Fin n)).Adj (finSigmaFinEquiv.symm v).1 i} X) :=
    composeUpdateAsPlugIso (⊥ : SimpleGraph (Fin n)) F i X
  rw [hR] at e1
  exact e1.trans (FinVertexLabeledGraph.Iso.plugEmptySet _ X)

private theorem derives_compose_par_extract {n : ℕ} (Q : SimpleGraph (Fin n))
    (X Y : Fin n → Graph) :
    Derives GS (skeletonCompose Q (fun i ↦ parGraph (X i) (Y i)))
      (parGraph (skeletonCompose Q X) (bigParGraph Y)) := by
  have haux : ∀ k : ℕ, k ≤ n →
      Derives GS (skeletonCompose Q (fun i ↦ parGraph (X i) (Y i)))
        (parGraph
          (skeletonCompose Q (fun i : Fin n ↦ if i.1 < k then X i else parGraph (X i) (Y i)))
          (bigParGraph (fun i : Fin n ↦ if i.1 < k then Y i else unitGraph))) := by
    intro k hk
    induction k with
    | zero =>
      have hL : (fun i : Fin n ↦ if i.1 < 0 then X i else parGraph (X i) (Y i)) =
          (fun i ↦ parGraph (X i) (Y i)) := by funext i; simp
      have hRcard : (bigParGraph (fun i : Fin n ↦ if i.1 < 0 then Y i else unitGraph)).card =
        0 := by
        change (graphBigPar (fun i : Fin n ↦ if i.1 < 0 then Y i else unitGraph)).card = 0
        rw [graphBigPar_card]
        simp
      rw [hL]
      exact OpenDerives.of_iso
        ((FinVertexLabeledGraph.Iso.parEmpty _).symm.trans
          (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
            (isoEmptyOfCardZero hRcard).symm))
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      let F : Fin n → Graph := fun i ↦ if i.1 < k then X i else parGraph (X i) (Y i)
      let G : Fin n → Graph := fun i ↦ if i.1 < k then Y i else unitGraph
      let F' : Fin n → Graph := fun i ↦ if i.1 < k + 1 then X i else parGraph (X i) (Y i)
      let G' : Fin n → Graph := fun i ↦ if i.1 < k + 1 then Y i else unitGraph
      have hF_upd : Function.update F idx (parGraph (X idx) (Y idx)) = F := by
        have h : F idx = parGraph (X idx) (Y idx) := by simp [F, idx]
        rw [← h, Function.update_eq_self]
      have hF'_eq : Function.update F idx (X idx) = F' := by
        funext i
        by_cases h : i = idx
        · subst h; simp [F', idx]
        · have hne : i.1 ≠ k := fun heq ↦ h (Fin.ext heq)
          simp only [Function.update_of_ne h, F, F']
          by_cases hlt : i.1 < k
          · have hlt' : i.1 < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i.1 < k + 1 := by omega
            simp [hlt, hlt']
      have hG_upd : Function.update G idx unitGraph = G := by
        have h : G idx = unitGraph := by simp [G, idx]
        rw [← h, Function.update_eq_self]
      have hG'_eq : Function.update G idx (Y idx) = G' := by
        funext i
        by_cases h : i = idx
        · subst h; simp [G', idx]
        · have hne : i.1 ≠ k := fun heq ↦ h (Fin.ext heq)
          simp only [Function.update_of_ne h, G, G']
          by_cases hlt : i.1 < k
          · have hlt' : i.1 < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i.1 < k + 1 := by omega
            simp [hlt, hlt']
      let C := skeletonCompose Q (Function.update F idx unitGraph)
      let R : Set (Fin C.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 idx}
      have eLeft1 : GraphIso (skeletonCompose Q F) (contextPlug C R (parGraph (X idx) (Y idx))) :=
        (FinVertexLabeledGraph.Iso.ofEq (by rw [hF_upd])).trans
          (composeUpdateAsPlugIso Q F idx (parGraph (X idx) (Y idx)))
      have eLeft2 : GraphIso (contextPlug C R (X idx)) (skeletonCompose Q F') :=
        (composeUpdateAsPlugIso Q F idx (X idx)).symm.trans
          (FinVertexLabeledGraph.Iso.ofEq (by rw [hF'_eq]))
      have dExtract : Derives GS (skeletonCompose Q F) (parGraph (skeletonCompose Q F') (Y idx)) :=
        (OpenDerives.of_iso eLeft1).trans
          ((derives_plug_par_right C R (X idx) (Y idx)).trans
            (OpenDerives.of_iso
              (FinVertexLabeledGraph.Iso.parCongr eLeft2 (FinVertexLabeledGraph.Iso.refl _))))
      have eBigG : GraphIso (parGraph (Y idx) (bigParGraph G)) (bigParGraph G') :=
        FinVertexLabeledGraph.Iso.parComm.trans
          ((FinVertexLabeledGraph.Iso.ofEq (by rw [hG_upd])).trans
            ((bigPar_update_iso G idx (Y idx)).symm.trans
              (FinVertexLabeledGraph.Iso.ofEq (by rw [hG'_eq]))))
      exact (ih (Nat.le_of_succ_le hk)).trans
        ((OpenDerives.par dExtract (OpenDerives.refl _ _)).trans
          (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parAssoc.trans
            (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _) eBigG))))
  have hfin := haux n le_rfl
  have hX : (fun i : Fin n ↦ if i.1 < n then X i else parGraph (X i) (Y i)) = X := by
    funext i; simp [i.isLt]
  have hY : (fun i : Fin n ↦ if i.1 < n then Y i else unitGraph) = Y := by
    funext i; simp [i.isLt]
  rwa [hX, hY] at hfin

private theorem prime_ne_bot_of_four_le {n : ℕ} (hn : 4 ≤ n) {P : SimpleGraph (Fin n)}
    (hP : P.IsPrimeGraph) : P ≠ ⊥ := by
  intro hbot; subst hbot
  let M : Set (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hM : (⊥ : SimpleGraph (Fin n)).IsModule M := fun _ _ _ _ _ _ ↦ by simp
  rcases hP hM with huniv | hSub
  · rcases (huniv ▸ Set.mem_univ (⟨2, by omega⟩ : Fin n) : (⟨2, by omega⟩ : Fin n) ∈ M) with
      h | h
    · have : (2 : ℕ) = 0 := congrArg Fin.val h; omega
    · have : (2 : ℕ) = 1 := congrArg Fin.val h; omega
  · have : (0 : ℕ) = 1 := congrArg Fin.val (hSub (Or.inl rfl) (Or.inr rfl))
    omega

/-! ### 1. Admissibility of `ai↑` (`thm:ai-up`) -/

/-- Theorem `thm:ai-up` (deep form): the atomic cut rule `ai↑` is deeply admissible for `GS`. -/
public theorem thm_ai_up_deep : IsDeepAdmissible GS aiur := by
  intro G S A B hab hGA
  rcases aiur_iff.mp hab with ⟨a, rfl, rfl⟩
  rcases lem_conred hGA with ⟨C₁, R₁, L, d3, d2, d1⟩
  rcases lem_splitting_tens d2 with ⟨C₂, R₂, K_a, K_na, d4, d6, d7, d5⟩
  rcases lem_splitting_atom d6 with ⟨C₃, R₃, d8, d9⟩
  rcases lem_splitting_atom d7 with ⟨C₄, R₄, d10, d11⟩
  rw [atomDual_dual] at d10
  have hAidr : Proves GS (parGraph (atomGraph (atomDual a)) (atomGraph a)) :=
    OpenDerives.of_step (by simp [GS_eq]) (aidr_iff.mpr ⟨a, rfl, rfl⟩)
  have hStep4 : Proves GS (parGraph (atomGraph (atomDual a)) (contextPlug C₄ R₄ (atomGraph a))) :=
    (proves_plug_of_proves d11 hAidr).trans
      (derives_plug_par_left C₄ R₄ (atomGraph (atomDual a)) (atomGraph a))
  have hStep3 : Proves GS (parGraph (contextPlug C₃ R₃ (atomGraph (atomDual a)))
      (contextPlug C₄ R₄ (atomGraph a))) :=
    (proves_plug_of_proves d9 hStep4).trans
      (derives_plug_par_right C₃ R₃ (atomGraph (atomDual a)) (contextPlug C₄ R₄ (atomGraph a)))
  have hL : Proves GS L :=
    (proves_plug_of_proves d5 (hStep3.trans (OpenDerives.par d8 d10))).trans d4
  have hLunit : Proves GS (parGraph L unitGraph) :=
    OpenProves.of_iso (FinVertexLabeledGraph.Iso.parEmpty L).symm hL
  exact (proves_plug_of_proves d1 hLunit).trans (d3 unitGraph)

/-- Theorem `thm:ai-up`: the atomic cut rule `ai↑` is admissible for `GS`. -/
public theorem thm_ai_up : IsAdmissible GS aiur := thm_ai_up_deep.to_isAdmissible

/-! ### 2. Admissibility of `ss↑` (`thm:ss-up`) -/

/-- Theorem `thm:ss-up` (deep form): the super-switch up-rule `ss↑` is deeply admissible for
`GS`. -/
public theorem thm_ss_up_deep : IsDeepAdmissible GS ssur := by
  intro G S X Y hss hGX
  rcases ssur_iff.mp hss with ⟨B, T, A, _, _, rfl, rfl⟩
  rcases lem_conred hGX with ⟨C₁, R₁, L, d3, d2, d1⟩
  rcases lem_splitting_tens d2 with ⟨C₂, R₂, K_B, K_A, d4, d6, d7, d5⟩
  have dB : Derives GS B (parGraph K_A (contextPlug B T A)) :=
    (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugEmpty B T).symm).trans
      ((OpenDerives.plug B T d7).trans (derives_plug_par_left B T K_A A))
  have hKBA : Proves GS (parGraph (parGraph K_B K_A) (contextPlug B T A)) :=
    OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
      (d6.trans (OpenDerives.par (OpenDerives.refl _ _) dB))
  have hLBA : Proves GS (parGraph L (contextPlug B T A)) :=
    (proves_plug_of_proves d5 hKBA).trans
      ((derives_plug_par_right C₂ R₂ (parGraph K_B K_A) (contextPlug B T A)).trans
        (OpenDerives.par d4 (OpenDerives.refl _ _)))
  exact (proves_plug_of_proves d1 hLBA).trans (d3 (contextPlug B T A))

/-- Theorem `thm:ss-up`: the super-switch up-rule `ss↑` is admissible for `GS`. -/
public theorem thm_ss_up : IsAdmissible GS ssur := thm_ss_up_deep.to_isAdmissible

/-! ### 3. Admissibility of `p↑` (`thm:p-up`) -/

private theorem seqStep_SGSu_card_le {H K : Graph} (hs : SeqStep SGSu H K) : K.card ≤ H.card := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, hHA, hKB⟩
  have hBA : B.card ≤ A.card := by
    rw [SGSu_eq] at hr
    rcases hr with rfl | rfl | rfl
    · rcases aiur_iff.mp hab with ⟨a, rfl, rfl⟩
      have h0 : unitGraph.card = 0 := FinVertexLabeledGraph.empty_card
      omega
    · rcases ssur_iff.mp hab with ⟨B₀, S₀, A₀, _, _, rfl, rfl⟩
      change (FinVertexLabeledGraph.plug B₀ S₀ A₀).card ≤ (FinVertexLabeledGraph.tens B₀ A₀).card
      rw [FinVertexLabeledGraph.plug_card, FinVertexLabeledGraph.tens_card]
    · have hle := obs_size_gur_le (rulePur_imp_ruleGur hab)
      omega
  have hH : H.card = C.card + A.card := by
    rw [card_eq_of_equiv hHA]; exact FinVertexLabeledGraph.plug_card C R A
  have hK : K.card = C.card + B.card := by
    rw [card_eq_of_equiv hKB]; exact FinVertexLabeledGraph.plug_card C R B
  omega

private theorem seqDeriv_SGSu_card_le {X Y : Graph} (d : SeqDeriv SGSu X Y) : Y.card ≤ X.card := by
  induction d with
  | iso hXY => exact le_of_eq (card_eq_of_equiv hXY).symm
  | snoc _ hs ih => exact le_trans (seqStep_SGSu_card_le hs) ih

private theorem seqDeriv_SGSu_elim {k : ℕ}
    (ih : ∀ (C : Graph) (R : Set (Fin C.card)) (A B : Graph),
      pur A B → A.card < k → Proves GS (contextPlug C R A) → Proves GS (contextPlug C R B))
    {X Y : Graph} (hX : X.card < k) (d : SeqDeriv SGSu X Y) :
    ∀ (C : Graph) (R : Set (Fin C.card)),
      Proves GS (contextPlug C R X) → Proves GS (contextPlug C R Y) := by
  induction d with
  | iso hXY =>
    intro C R hCX; rcases hXY with ⟨e⟩
    exact OpenProves.of_iso (FinVertexLabeledGraph.Iso.plugCongr
      (FinVertexLabeledGraph.Iso.refl C) e (fun _ ↦ Iff.rfl)) hCX
  | @snoc H K d' hs ihd =>
    intro C R hCX
    have hCH : Proves GS (contextPlug C R H) := ihd C R hCX
    have hHle : H.card ≤ X.card := seqDeriv_SGSu_card_le d'
    rcases hs with ⟨C', R', A', B', r, hr, hab, ⟨eHA⟩, ⟨eKB⟩⟩
    let R'' : Set (Fin (contextPlug C R C').card) :=
      {v | match finSumFinEquiv.symm v with | .inl x => x ∈ R | .inr y => y ∈ R'}
    have e1 : GraphIso (contextPlug C R H) (contextPlug (contextPlug C R C') R'' A') :=
      (FinVertexLabeledGraph.Iso.plugCongr (FinVertexLabeledGraph.Iso.refl C) eHA
        (fun _ ↦ Iff.rfl)).trans (plugAssocIso C C' R R' A')
    have e2 : GraphIso (contextPlug (contextPlug C R C') R'' B') (contextPlug C R K) :=
      (plugAssocIso C C' R R' B').symm.trans
        (FinVertexLabeledGraph.Iso.plugCongr (FinVertexLabeledGraph.Iso.refl C) eKB.symm
          (fun _ ↦ Iff.rfl))
    have hA' : Proves GS (contextPlug (contextPlug C R C') R'' A') := OpenProves.of_iso e1 hCH
    have hB' : Proves GS (contextPlug (contextPlug C R C') R'' B') := by
      rw [SGSu_eq] at hr
      rcases hr with rfl | rfl | rfl
      · exact thm_ai_up_deep _ _ _ _ hab hA'
      · exact thm_ss_up_deep _ _ _ _ hab hA'
      · have hAcard : A'.card ≤ H.card := by
          rw [card_eq_of_iso eHA]; change A'.card ≤ C'.card + A'.card; omega
        exact ih _ _ _ _ hab (lt_of_le_of_lt (le_trans hAcard hHle) hX) hA'
    exact OpenProves.of_iso e2 hB'

private theorem compose_update_unit_card_lt {n : ℕ} (Q : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (j : Fin n) (hj : 0 < (M j).card) :
    (skeletonCompose Q (Function.update M j unitGraph)).card < (skeletonCompose Q M).card := by
  change (FinVertexLabeledGraph.compose Q (Function.update M j unitGraph)).card <
    (FinVertexLabeledGraph.compose Q M).card
  rw [FinVertexLabeledGraph.compose_card, FinVertexLabeledGraph.compose_card]
  exact Finset.sum_lt_sum (fun i _ ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]) ⟨j, Finset.mem_univ j, by simpa using hj⟩

private theorem compose_update_unit_card_le {n : ℕ} (Q : SimpleGraph (Fin n)) (N : Fin n → Graph)
    (j : Fin n) :
    (skeletonCompose Q (Function.update N j unitGraph)).card ≤ (skeletonCompose Q N).card := by
  change (FinVertexLabeledGraph.compose Q (Function.update N j unitGraph)).card ≤
    (FinVertexLabeledGraph.compose Q N).card
  rw [FinVertexLabeledGraph.compose_card, FinVertexLabeledGraph.compose_card]
  exact Finset.sum_le_sum fun i _ ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]

private theorem thm_p_up_deep_aux : ∀ k : ℕ,
    ∀ (G : Graph) (S : Set (Fin G.card)) (A B : Graph),
      pur A B → A.card = k → Proves GS (contextPlug G S A) → Proves GS (contextPlug G S B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G S A B hpur hAcard hGA
    rcases pur_iff.mp hpur with ⟨n, P, M, N, hn, hP, hM, rfl, rfl⟩
    let Bconcl := bigParGraph (fun i ↦ tensGraph (M i) (N i))
    rcases lem_conred hGA with ⟨C₁, R₁, L, d3, d2, d1⟩
    rcases lem_splitting_tens d2 with ⟨C₂, R₂, L_P, L_nP, d4, d5, d6, d7⟩
    rcases lem_splitting_prime (by omega) P (prime_ne_bot_of_four_le hn hP) hP M hM d5 with
      ⟨C₃, R₃, K, d8, dKi, d9⟩ | ⟨C₄, R₄, H_X, H_Y, j, d10, dX, dY, d11⟩
    · -- Case (A): prime splitting matched P[M] against P̄[K]
      have dNi : ∀ i : Fin n, Derives GS (N i) (parGraph (K i) (tensGraph (M i) (N i))) :=
        fun i ↦
          ((OpenDerives.of_iso (FinVertexLabeledGraph.Iso.emptyTens (N i)).symm).trans
            (OpenDerives.tens (dKi i) (OpenDerives.refl _ _))).trans (switch_GS (K i) (M i) (N i))
      have dCompose : Derives GS (skeletonCompose Pᶜ N)
          (parGraph (skeletonCompose Pᶜ K) Bconcl) :=
        (OpenDerives.compose Pᶜ dNi).trans
          (derives_compose_par_extract Pᶜ K (fun i ↦ tensGraph (M i) (N i)))
      have hPar1 : Proves GS (parGraph (skeletonCompose Pᶜ K) (parGraph L_nP Bconcl)) :=
        OpenProves.of_iso
          ((FinVertexLabeledGraph.Iso.parAssoc.symm.trans
            (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
              (FinVertexLabeledGraph.Iso.refl _))).trans FinVertexLabeledGraph.Iso.parAssoc)
          (d6.trans (OpenDerives.par (OpenDerives.refl _ _) dCompose))
      have hPar2 : Proves GS (parGraph (parGraph L_P L_nP) Bconcl) :=
        OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
          ((proves_plug_of_proves d9 hPar1).trans
            ((derives_plug_par_right C₃ R₃ (skeletonCompose Pᶜ K) (parGraph L_nP Bconcl)).trans
              (OpenDerives.par d8 (OpenDerives.refl _ _))))
      have hPar3 : Proves GS (parGraph L Bconcl) :=
        (proves_plug_of_proves d7 hPar2).trans
          ((derives_plug_par_right C₂ R₂ (parGraph L_P L_nP) Bconcl).trans
            (OpenDerives.par d4 (OpenDerives.refl _ _)))
      exact (proves_plug_of_proves d1 hPar3).trans (d3 Bconcl)
    · -- Case (B): prime splitting separated fiber j
      let M' := Function.update M j unitGraph
      let N' := Function.update N j unitGraph
      let PM' := skeletonCompose P M'
      let PN' := skeletonCompose Pᶜ N'
      let R_Nj : Set (Fin PN'.card) := {v | Pᶜ.Adj (finSigmaFinEquiv.symm v).1 j}
      let R_CN : Set (Fin (parGraph L_nP PN').card) :=
        {v | ∃ c₂, finSumFinEquiv.symm v = .inr c₂ ∧ c₂ ∈ R_Nj}
      have ePlugN : ∀ Y : Graph,
          GraphIso (parGraph L_nP (skeletonCompose Pᶜ (Function.update N j Y)))
            (contextPlug (parGraph L_nP PN') R_CN Y) := fun Y ↦
        (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl L_nP)
          (composeUpdateAsPlugIso Pᶜ N j Y)).trans (parPlugRightIso L_nP PN' R_Nj Y)
      have hd6Plug : Proves GS (contextPlug (parGraph L_nP PN') R_CN (N j)) :=
        OpenProves.of_iso
          ((FinVertexLabeledGraph.Iso.ofEq (by rw [Function.update_eq_self])).trans
            (ePlugN (N j))) d6
      rcases lem_conred hd6Plug with ⟨C₅, R₅, K_Nj, d12, d13, d14⟩
      have hC5' : Proves GS (parGraph (parGraph (N j) L_nP) PN') := by
        have h1 : Proves GS (parGraph (contextPlug C₅ R₅ K_Nj) (N j)) :=
          (proves_plug_of_proves d14 d13).trans (derives_plug_par_right C₅ R₅ K_Nj (N j))
        have d2u : Derives GS (contextPlug C₅ R₅ K_Nj) (parGraph L_nP PN') :=
          (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugCongr
            (FinVertexLabeledGraph.Iso.refl C₅) (FinVertexLabeledGraph.Iso.parEmpty K_Nj).symm
            (fun _ ↦ Iff.rfl))).trans
            ((d12 unitGraph).trans (OpenDerives.of_iso (ePlugN unitGraph).symm))
        exact OpenProves.of_iso
          (FinVertexLabeledGraph.Iso.parComm.trans FinVertexLabeledGraph.Iso.parAssoc.symm)
          (h1.trans (OpenDerives.par d2u (OpenDerives.refl _ _)))
      have dNj : Derives GS (N j) (parGraph H_X (tensGraph (M j) (N j))) :=
        (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.emptyTens (N j)).symm).trans
          ((OpenDerives.tens dX (OpenDerives.refl _ _)).trans (switch_GS H_X (M j) (N j)))
      have hSw2 : Proves GS
          (parGraph (parGraph H_Y (parGraph (parGraph H_X (tensGraph (M j) (N j))) L_nP))
            (tensGraph PM' PN')) :=
        ((proves_tens_of_proves dY hC5').trans
          (switch_par_tens_GS H_Y PM' (parGraph (N j) L_nP) PN')).trans
          (OpenDerives.par
            (OpenDerives.par (OpenDerives.refl _ _) (OpenDerives.par dNj (OpenDerives.refl _ _)))
            (OpenDerives.refl _ _))
      let Tail := parGraph L_nP (parGraph (tensGraph (M j) (N j)) (tensGraph PM' PN'))
      have hTail1 : Proves GS (parGraph (parGraph H_X H_Y) Tail) :=
        OpenProves.of_iso
          ((FinVertexLabeledGraph.Iso.parCongr
            ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
              (FinVertexLabeledGraph.Iso.parAssoc.trans
                (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
                  FinVertexLabeledGraph.Iso.parComm))).trans
              (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                  (FinVertexLabeledGraph.Iso.refl _))))
            (FinVertexLabeledGraph.Iso.refl _)).trans
            (FinVertexLabeledGraph.Iso.parAssoc.trans
              (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _)
                FinVertexLabeledGraph.Iso.parAssoc))) hSw2
      have hTail3 : Proves GS
          (parGraph (parGraph L_P L_nP) (parGraph (tensGraph (M j) (N j)) (tensGraph PM' PN'))) :=
        OpenProves.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm
          ((proves_plug_of_proves d11 hTail1).trans
            ((derives_plug_par_right C₄ R₄ (parGraph H_X H_Y) Tail).trans
              (OpenDerives.par d10 (OpenDerives.refl _ _))))
      have hCtxX : Proves GS
          (contextPlug (parGraph L (tensGraph (M j) (N j))) ∅ (tensGraph PM' PN')) :=
        OpenProves.of_iso
          (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
            (FinVertexLabeledGraph.Iso.plugEmptySet _ _).symm)
          ((proves_plug_of_proves d7 hTail3).trans
            ((derives_plug_par_right C₂ R₂ (parGraph L_P L_nP) _).trans
              (OpenDerives.par d4 (OpenDerives.refl _ _))))
      have hM'N' : ∀ i : Fin n, (M' i).card = 0 → (N' i).card = 0 := fun i hi ↦ by
        by_cases h : i = j
        · subst h; simp [N']
        · simp only [M', Function.update_of_ne h] at hi
          exact absurd hi (Nat.ne_of_gt (hM i))
      have hXlt : (tensGraph PM' PN').card < k := by
        rw [← hAcard]
        change (skeletonCompose P (Function.update M j unitGraph)).card +
            (skeletonCompose Pᶜ (Function.update N j unitGraph)).card <
          (skeletonCompose P M).card + (skeletonCompose Pᶜ N).card
        have h1 := compose_update_unit_card_lt P M j (hM j)
        have h2 := compose_update_unit_card_le Pᶜ N j
        omega
      have hCtxY : Proves GS (contextPlug (parGraph L (tensGraph (M j) (N j))) ∅
          (bigParGraph (fun i ↦ tensGraph (M' i) (N' i)))) :=
        seqDeriv_SGSu_elim (fun C R A' B' hpur' hlt h' ↦ ih A'.card hlt C R A' B' hpur' rfl h')
          hXlt (seqDeriv_iff_derives.mpr (lem_g_up_skeleton P M' N' hM'N'))
          (parGraph L (tensGraph (M j) (N j))) ∅ hCtxX
      have hLY : Proves GS (parGraph L (parGraph (tensGraph (M j) (N j))
          (bigParGraph (fun i ↦ tensGraph (M' i) (N' i))))) :=
        OpenProves.of_iso
          ((FinVertexLabeledGraph.Iso.plugEmptySet _ _).trans FinVertexLabeledGraph.Iso.parAssoc)
          hCtxY
      have eFibers : GraphIso (bigParGraph (fun i ↦ tensGraph (M' i) (N' i)))
          (bigParGraph (Function.update (fun i ↦ tensGraph (M i) (N i)) j unitGraph)) :=
        FinVertexLabeledGraph.Iso.composeCongr SimpleGraph.Iso.refl fun i ↦ by
          by_cases h : i = j
          · subst h
            have h0 : (tensGraph (M' i) (N' i)).card = 0 := by
              change (FinVertexLabeledGraph.tens (M' i) (N' i)).card = 0
              rw [FinVertexLabeledGraph.tens_card]; simp [M', N']
            exact (isoEmptyOfCardZero h0).trans (FinVertexLabeledGraph.Iso.ofEq (by simp))
          · exact FinVertexLabeledGraph.Iso.ofEq (by simp [M', N', Function.update_of_ne h])
      have eMerge : GraphIso (parGraph (tensGraph (M j) (N j))
          (bigParGraph (fun i ↦ tensGraph (M' i) (N' i)))) Bconcl :=
        (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl _) eFibers).trans
          (FinVertexLabeledGraph.Iso.parComm.trans
            ((bigPar_update_iso (fun i ↦ tensGraph (M i) (N i)) j
              (tensGraph (M j) (N j))).symm.trans
              (FinVertexLabeledGraph.Iso.ofEq (by rw [Function.update_eq_self]))))
      exact (proves_plug_of_proves d1 (OpenProves.of_iso
        (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl L) eMerge) hLY)).trans
        (d3 Bconcl)

/-- Theorem `thm:p-up` (deep form): the prime up-rule `p↑` is deeply admissible for `GS`. -/
public theorem thm_p_up_deep : IsDeepAdmissible GS pur := fun G S A B hpur hGA ↦
  thm_p_up_deep_aux A.card G S A B hpur rfl hGA

/-- Theorem `thm:p-up`: the prime up-rule `p↑` is admissible for `GS`. -/
public theorem thm_p_up : IsAdmissible GS pur := thm_p_up_deep.to_isAdmissible

/-! ### 4–7. Up-fragment admissibility, cut elimination, and equivalence of `GS`, `GS+`, `SGS` -/

private theorem seqDeriv_elim_of_deepAdmissible {S S' : System}
    (h : ∀ r ∈ S', IsDeepAdmissible S r) {G H : Graph} (d : SeqDeriv S' G H) :
    Proves S G → Proves S H := by
  induction d with
  | iso hGH => intro hG; rcases hGH with ⟨e⟩; exact OpenProves.of_iso e hG
  | snoc _ hs ih =>
    intro hG
    rcases hs with ⟨C, R, A, B, r, hr, hab, ⟨eHA⟩, ⟨eKB⟩⟩
    exact OpenProves.of_iso eKB.symm (h r hr C R A B hab (OpenProves.of_iso eHA (ih hG)))

/-- Theorem `thm:up` (deep form): the entire up-fragment `{ai↑, ss↑, p↑}` is deeply admissible
for `GS`. -/
public theorem thm_up_deep :
    IsDeepAdmissible GS aiur ∧ IsDeepAdmissible GS ssur ∧ IsDeepAdmissible GS pur :=
  ⟨thm_ai_up_deep, thm_ss_up_deep, thm_p_up_deep⟩

/-- Theorem `thm:up`: the entire up-fragment `{ai↑, ss↑, p↑}` is admissible for `GS`. -/
public theorem thm_up :
    IsAdmissible GS aiur ∧ IsAdmissible GS ssur ∧ IsAdmissible GS pur :=
  ⟨thm_ai_up, thm_ss_up, thm_p_up⟩

/-- Theorem `thm:cut` (deep form): the general cut rule `i↑` is deeply admissible for `GS`. -/
public theorem thm_cut_deep : IsDeepAdmissible GS iur := by
  intro C R G H hiu hCG
  refine seqDeriv_elim_of_deepAdmissible ?_
    (seqDeriv_iff_derives.mpr (OpenDerives.plug C R (cor_identity_up G H hiu))) hCG
  intro r hr; rw [SGSu_eq] at hr
  rcases hr with rfl | rfl | rfl
  · exact thm_ai_up_deep
  · exact thm_ss_up_deep
  · exact thm_p_up_deep

/-- Theorem `thm:cut`: the general cut rule `i↑` is admissible for `GS`. -/
public theorem thm_cut : IsAdmissible GS iur := thm_cut_deep.to_isAdmissible

/-- Provability in `GS+ = GS ∪ {ss↑}` coincides with provability in `GS`. -/
public theorem proves_GSplus_iff (G : Graph) : Proves GSplus G ↔ Proves GS G := by
  constructor
  · intro h
    refine seqDeriv_elim_of_deepAdmissible ?_ (seqDeriv_iff_derives.mpr h) proves_unit
    intro r hr; rw [GSplus_eq] at hr
    rcases hr with hrGS | rfl
    · exact IsDeepAdmissible.of_mem hrGS
    · exact thm_ss_up_deep
  · exact OpenProves.mono (systemGS_subset_systemGSplus atomDual)

/-- Corollary `cor:gs-sgs`: a graph is provable in `SGS` iff it is provable in `GS`. -/
public theorem cor_gs_sgs (G : Graph) : Proves SGS G ↔ Proves GS G := by
  constructor
  · intro h
    refine seqDeriv_elim_of_deepAdmissible ?_ (seqDeriv_iff_derives.mpr h) proves_unit
    intro r hr; rw [SGS_eq] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact IsDeepAdmissible.of_mem (by simp [GS_eq])
    · exact IsDeepAdmissible.of_mem (by simp [GS_eq])
    · exact IsDeepAdmissible.of_mem (by simp [GS_eq])
    · exact thm_p_up_deep
    · exact thm_ss_up_deep
    · exact thm_ai_up_deep
  · exact OpenProves.mono (systemGS_subset_systemSGS atomDual)

/-! ### 8–11. Deduction theorem, context congruence, consistency, and transitivity -/

/-- Corollary `cor:deduction`: equivalence between `⊢_{GS} G ⊸ H`, `⊢_{GS} Ḡ ⅋ H`,
`⊢_{SGS} Ḡ ⅋ H`, and `G ⊢_{SGS} H`. -/
public theorem cor_deduction (G H : Graph) :
    (Proves GS (impGraph G H) ↔ Proves GS (parGraph (dualGraph G) H)) ∧
    (Proves GS (parGraph (dualGraph G) H) ↔ Proves SGS (parGraph (dualGraph G) H)) ∧
    (Proves SGS (parGraph (dualGraph G) H) ↔ Derives SGS G H) := by
  refine ⟨Iff.rfl, (cor_gs_sgs _).symm, ⟨?_, ?_⟩⟩
  · intro h
    have hsw : IsDerivable SGS swir :=
      lem_switch_of_ssdr (RuleDerivable.of_mem (by simp [SGS_eq]))
    have d1 : Derives SGS G (tensGraph (parGraph H (dualGraph G)) G) :=
      ((OpenDerives.of_iso (FinVertexLabeledGraph.Iso.tensEmpty G).symm).trans
        (OpenDerives.tens (OpenDerives.refl _ G) h)).trans
        (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.tensComm.trans
          (FinVertexLabeledGraph.Iso.tensCongr FinVertexLabeledGraph.Iso.parComm
            (FinVertexLabeledGraph.Iso.refl G))))
    have d2 : Derives SGS (tensGraph (parGraph H (dualGraph G)) G)
        (parGraph (tensGraph G (dualGraph G)) H) :=
      (hsw _ _ (swir_iff.mpr ⟨H, dualGraph G, G, rfl, rfl⟩)).trans
        (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parComm.trans
          (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.tensComm
            (FinVertexLabeledGraph.Iso.refl H))))
    have dCut : Derives SGS (tensGraph G (dualGraph G)) unitGraph :=
      OpenDerives.mono (systemSGSu_subset_systemSGS atomDual)
        (cor_identity_up _ _ (iur_iff.mpr ⟨G, rfl, rfl⟩))
    exact d1.trans (d2.trans ((OpenDerives.par dCut (OpenDerives.refl _ H)).trans
      (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.emptyPar H))))
  · intro d
    exact (OpenProves.mono (systemGS_subset_systemSGS atomDual)
      (cor_identity_down _ _ (idr_iff.mpr ⟨G, rfl, rfl⟩))).trans
      (OpenDerives.par (OpenDerives.refl _ _) d)

/-- Compact form of Corollary `cor:deduction`: `⊢_{GS} G ⊸ H` iff `G ⊢_{SGS} H`. -/
public theorem cor_deduction_iff (G H : Graph) :
    Proves GS (impGraph G H) ↔ Derives SGS G H :=
  have h := cor_deduction G H
  h.1.trans (h.2.1.trans h.2.2)

/-- Corollary `cor:context`: `GS`-provable linear implication is a congruence for context
plugging. -/
public theorem cor_context (G H C : Graph) (R : Set (Fin C.card)) :
    Proves GS (impGraph G H) →
      Proves GS (impGraph (contextPlug C R G) (contextPlug C R H)) := fun h ↦
  (cor_deduction_iff _ _).mpr (OpenDerives.plug C R ((cor_deduction_iff G H).mp h))

private theorem gs_step_concl_card_ge_two {H K : Graph} (hs : SeqStep GS H K) : 2 ≤ K.card := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, _, hKB⟩
  have hB : 2 ≤ B.card := by
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
      change 2 ≤ (FinVertexLabeledGraph.par (FinVertexLabeledGraph.single (atomDual a))
        (FinVertexLabeledGraph.single a)).card
      rw [FinVertexLabeledGraph.par_card, FinVertexLabeledGraph.single_card,
        FinVertexLabeledGraph.single_card]
    · rcases ssdr_iff.mp hab with ⟨B₀, S₀, A₀, ⟨s, _⟩, hA₀, rfl, rfl⟩
      have hB₀ : 0 < B₀.card := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ s)
      change 2 ≤ B₀.card + A₀.card; omega
    · rcases pdr_iff.mp hab with ⟨n, P, M, N, hn, _, hM, rfl, rfl⟩
      have hMge : n ≤ (skeletonCompose Pᶜ M).card := by
        change n ≤ (FinVertexLabeledGraph.compose Pᶜ M).card
        rw [FinVertexLabeledGraph.compose_card]
        have h1 : ∑ _i : Fin n, 1 ≤ ∑ i : Fin n, (M i).card :=
          Finset.sum_le_sum fun i _ ↦ Nat.succ_le_of_lt (hM i)
        simpa using h1
      change 2 ≤ (skeletonCompose Pᶜ M).card + (skeletonCompose P N).card; omega
  have hK : K.card = C.card + B.card := by
    rw [card_eq_of_equiv hKB]; exact FinVertexLabeledGraph.plug_card C R B
  omega

private theorem not_proves_of_card_one {G : Graph} (hcard : G.card = 1) : ¬ Proves GS G := by
  intro h
  cases seqDeriv_iff_derives.mpr h with
  | iso hIso =>
    have hc := card_eq_of_equiv hIso
    change unitGraph.card = G.card at hc
    have h0 : unitGraph.card = 0 := FinVertexLabeledGraph.empty_card
    omega
  | snoc _ hs =>
    have h2 := gs_step_concl_card_ge_two hs; omega

private theorem derives_from_aidr_of_seqDeriv {H G : Graph} (d : SeqDeriv GS H G)
    (hH : H.card = 0) (hG : 0 < G.card) :
    ∃ a : Atom, Derives GS (parGraph (atomGraph (atomDual a)) (atomGraph a)) G := by
  induction d with
  | iso hIso => have := card_eq_of_equiv hIso; omega
  | @snoc M K d' hs ih =>
    by_cases hM : M.card = 0
    · rcases hs with ⟨C, R, A, B, r, hr, hab, hMA, hKB⟩
      have hCA : C.card + A.card = 0 := by
        have h1 := card_eq_of_equiv hMA
        have h2 : (contextPlug C R A).card = C.card + A.card :=
          FinVertexLabeledGraph.plug_card C R A
        omega
      have hC0 : C.card = 0 := by omega
      have hA0 : A.card = 0 := by omega
      rw [GS_eq] at hr
      rcases hr with rfl | rfl | rfl
      · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
        rcases hKB with ⟨eKB⟩
        exact ⟨a, OpenDerives.of_iso ((plugZeroCardIso hC0).symm.trans eKB.symm)⟩
      · rcases ssdr_iff.mp hab with ⟨B₀, S₀, A₀, _, hA₀, rfl, rfl⟩
        have : (contextPlug B₀ S₀ A₀).card = B₀.card + A₀.card :=
          FinVertexLabeledGraph.plug_card B₀ S₀ A₀
        omega
      · rcases pdr_iff.mp hab with ⟨n, P, M₀, N₀, hn, _, hM₀, rfl, rfl⟩
        have hpos : 0 < (bigTensGraph (fun i ↦ parGraph (M₀ i) (N₀ i))).card := by
          change 0 < (graphBigTens (fun i ↦ parGraph (M₀ i) (N₀ i))).card
          rw [graphBigTens_card]
          have h0 : 0 < (parGraph (M₀ ⟨0, by omega⟩) (N₀ ⟨0, by omega⟩)).card := by
            have := hM₀ ⟨0, by omega⟩
            change 0 < (M₀ ⟨0, by omega⟩).card + (N₀ ⟨0, by omega⟩).card; omega
          exact lt_of_lt_of_le h0
            (Finset.single_le_sum (f := fun i ↦ (parGraph (M₀ i) (N₀ i)).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
        omega
    · rcases ih (Nat.pos_of_ne_zero hM) with ⟨a, da⟩
      exact ⟨a, da.trans hs.to_derives⟩

/-- Corollary `cor:consistency`: `GS` is consistent — no non-empty graph and its dual are both
provable in `GS`. -/
public theorem cor_consistency (G : Graph) (hG : 0 < G.card) :
    Proves GS G → ¬ Proves GS (dualGraph G) := by
  intro h1 h2
  rcases derives_from_aidr_of_seqDeriv (seqDeriv_iff_derives.mpr h1) rfl hG with ⟨a, d⟩
  have hImp1 : Proves GS (impGraph (parGraph (atomGraph (atomDual a)) (atomGraph a)) G) :=
    (cor_deduction_iff _ _).mpr (OpenDerives.mono (systemGS_subset_systemSGS atomDual) d)
  have hDualAtom : dualGraph (parGraph (atomGraph (atomDual a)) (atomGraph a)) =
      tensGraph (atomGraph a) (atomGraph (atomDual a)) := by
    change (FinVertexLabeledGraph.par (atomGraph (atomDual a)) (atomGraph a)).dual atomDual = _
    rw [FinVertexLabeledGraph.dual_par]
    change tensGraph (dualGraph (atomGraph (atomDual a))) (dualGraph (atomGraph a)) = _
    rw [dual_atomGraph, dual_atomGraph, atomDual_dual]
  have hImp2 :
      Proves GS (impGraph (dualGraph G) (tensGraph (atomGraph a) (atomGraph (atomDual a)))) := by
    have hEq : impGraph (dualGraph G) (tensGraph (atomGraph a) (atomGraph (atomDual a))) =
        parGraph G (tensGraph (atomGraph a) (atomGraph (atomDual a))) := by
      change parGraph ((G.dual atomDual).dual atomDual) _ = _
      rw [FinVertexLabeledGraph.dual_dual atomDual_involutive]
    rw [hEq]
    have hImp1' : Proves GS (parGraph (tensGraph (atomGraph a) (atomGraph (atomDual a))) G) := by
      change Proves GS (parGraph (dualGraph (parGraph (atomGraph (atomDual a)) (atomGraph a))) G)
        at hImp1
      rwa [hDualAtom] at hImp1
    exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parComm hImp1'
  have hTens : Proves GS (tensGraph (atomGraph a) (atomGraph (atomDual a))) :=
    (cor_gs_sgs _).mp
      ((OpenProves.mono (systemGS_subset_systemSGS atomDual) h2).trans
        ((cor_deduction_iff _ _).mp hImp2))
  exact not_proves_of_card_one (FinVertexLabeledGraph.single_card a) ((cor_tensor _ _).mp hTens).1

/-- Transitivity of linear implication `⊸` in `GS` (`lem:trans` + `thm:cut`). -/
public theorem lem_trans_GS (A B C : Graph) :
    Proves GS (impGraph A B) → Proves GS (impGraph B C) → Proves GS (impGraph A C) :=
  lem_trans thm_cut_deep
    (IsDeepAdmissible.of_derivable (lem_switch_of_ssdr (RuleDerivable.of_mem (by simp [GS_eq]))))

/-! ### 12–13. General admissibility (`cor:adm`) and admissibility of `g↓`, `g↑` (`cor:g-adm`) -/

/-- Corollary `cor:adm` (deep form): any rule `r` whose instances `A ⊢ B` satisfy `⊢_{GS} A ⊸ B`
is deeply admissible for `GS`. -/
public theorem cor_adm (r : Rule) (h : ∀ A B : Graph, r A B → Proves GS (impGraph A B)) :
    IsDeepAdmissible GS r := fun C R A B hab hCA ↦
  (cor_gs_sgs _).mp
    ((OpenProves.mono (systemGS_subset_systemSGS atomDual) hCA).trans
      ((cor_deduction_iff _ _).mp (cor_context A B C R (h A B hab))))

/-- Corollary `cor:adm` (top-level form): any rule `r` whose instances `A ⊢ B` satisfy
`⊢_{GS} A ⊸ B` is admissible for `GS`. -/
public theorem cor_adm_top (r : Rule) (h : ∀ A B : Graph, r A B → Proves GS (impGraph A B)) :
    IsAdmissible GS r := (cor_adm r h).to_isAdmissible

private theorem proves_g_adm_eq {n : ℕ} (P : SimpleGraph (Fin n)) (M N : Fin n → Graph) :
    Proves GS (parGraph (bigParGraph (fun i ↦ tensGraph (dualGraph (M i)) (dualGraph (N i))))
      (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N))) := by
  let K : Fin n → Graph := fun i ↦ tensGraph (dualGraph (M i)) (dualGraph (N i))
  let M' : Fin n → Graph := fun i ↦ parGraph (M i) (K i)
  have hId : ∀ i : Fin n, Proves GS (parGraph (M' i) (N i)) := fun i ↦ by
    have h0 : Proves GS (parGraph (dualGraph (parGraph (M i) (N i))) (parGraph (M i) (N i))) :=
      cor_identity_down _ _ (idr_iff.mpr ⟨parGraph (M i) (N i), rfl, rfl⟩)
    have hEq : dualGraph (parGraph (M i) (N i)) = K i :=
      FinVertexLabeledGraph.dual_par atomDual (M i) (N i)
    rw [hEq] at h0
    exact OpenProves.of_iso (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
      (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
        (FinVertexLabeledGraph.Iso.refl _))) h0
  have hTens : Proves GS (bigTensGraph (fun i ↦ parGraph (M' i) (N i))) :=
    (OpenDerives.of_iso (isoEmptyOfCardZero (by simp)).symm).trans
      (OpenDerives.compose (⊤ : SimpleGraph (Fin n)) hId)
  have hM'N : ∀ i : Fin n, (M' i).card = 0 → (N i).card = 0 := fun i hi ↦ by
    have h1 : (M' i).card = (M i).card + ((dualGraph (M i)).card + (dualGraph (N i)).card) := by
      change (FinVertexLabeledGraph.par (M i)
          (FinVertexLabeledGraph.tens (dualGraph (M i)) (dualGraph (N i)))).card = _
      rw [FinVertexLabeledGraph.par_card, FinVertexLabeledGraph.tens_card]
    have h2 : (dualGraph (N i)).card = (N i).card := rfl
    omega
  have dG : Derives GS (bigTensGraph (fun i ↦ parGraph (M' i) (N i)))
      (parGraph (skeletonCompose Pᶜ M') (skeletonCompose Pᶜᶜ N)) :=
    lem_g_down_skeleton Pᶜ M' N hM'N
  rw [compl_compl] at dG
  exact OpenProves.of_iso
    ((FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
      (FinVertexLabeledGraph.Iso.refl _)).trans FinVertexLabeledGraph.Iso.parAssoc)
    ((hTens.trans dG).trans
      (OpenDerives.par (derives_compose_par_extract Pᶜ M K) (OpenDerives.refl _ _)))

/-- Corollary `cor:g-adm` (deep form): the unconstrained general rules `g↓` and `g↑` are deeply
admissible for `GS`. -/
public theorem cor_g_adm_deep : IsDeepAdmissible GS gdr ∧ IsDeepAdmissible GS gur := by
  constructor
  · apply cor_adm gdr
    intro A B h
    rcases gdr_iff.mp h with ⟨n, P, M, N, rfl, rfl⟩
    have hEq : impGraph (bigTensGraph (fun i ↦ parGraph (M i) (N i)))
        (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)) =
        parGraph (bigParGraph (fun i ↦ tensGraph (dualGraph (M i)) (dualGraph (N i))))
          (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)) := by
      change parGraph ((graphBigTens (fun i ↦ (M i).par (N i))).dual atomDual) _ = _
      rw [dual_graphBigTens]
      congr 1; congr 1; funext i
      exact FinVertexLabeledGraph.dual_par atomDual (M i) (N i)
    rw [hEq]
    exact proves_g_adm_eq P M N
  · apply cor_adm gur
    intro A B h
    rcases gur_iff.mp h with ⟨n, P, M, N, rfl, rfl⟩
    have h0 := proves_g_adm_eq P (fun i ↦ dualGraph (M i)) (fun i ↦ dualGraph (N i))
    have hD1 : (fun i ↦ tensGraph (dualGraph (dualGraph (M i))) (dualGraph (dualGraph (N i)))) =
        (fun i ↦ tensGraph (M i) (N i)) := by
      funext i
      change tensGraph ((M i).dual atomDual |>.dual atomDual)
        ((N i).dual atomDual |>.dual atomDual) = _
      rw [FinVertexLabeledGraph.dual_dual atomDual_involutive,
        FinVertexLabeledGraph.dual_dual atomDual_involutive]
    rw [hD1] at h0
    have hEq : impGraph (tensGraph (skeletonCompose P M) (skeletonCompose Pᶜ N))
        (bigParGraph (fun i ↦ tensGraph (M i) (N i))) =
        parGraph (parGraph (skeletonCompose Pᶜ (fun i ↦ dualGraph (M i)))
          (skeletonCompose P (fun i ↦ dualGraph (N i))))
          (bigParGraph (fun i ↦ tensGraph (M i) (N i))) := by
      change parGraph (((FinVertexLabeledGraph.compose P M).tens
        (FinVertexLabeledGraph.compose Pᶜ N)).dual atomDual) _ = _
      rw [FinVertexLabeledGraph.dual_tens, FinVertexLabeledGraph.dual_compose,
        FinVertexLabeledGraph.dual_compose, compl_compl]
    rw [hEq]
    exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parComm h0

/-- Corollary `cor:g-adm`: the unconstrained general rules `g↓` and `g↑` are admissible for
`GS`. -/
public theorem cor_g_adm : IsAdmissible GS gdr ∧ IsAdmissible GS gur :=
  ⟨cor_g_adm_deep.1.to_isAdmissible, cor_g_adm_deep.2.to_isAdmissible⟩

/-! ### 14. Negative examples from Sections 1 and 4 -/

private def mapLabels (σ : Atom → Atom) (G : Graph) : Graph :=
  ⟨G.card, ⟨G.graph, fun v ↦ σ (G.label v)⟩⟩

private def mapLabelsIso (σ : Atom → Atom) {G H : Graph} (e : GraphIso G H) :
    GraphIso (mapLabels σ G) (mapLabels σ H) :=
  LabeledGraph.Iso.ofEquiv e.toEquiv (fun {_ _} ↦ e.map_adj_iff)
    (fun v ↦ congrArg σ (e.map_label' v))

private theorem mapLabels_unit (σ : Atom → Atom) : mapLabels σ unitGraph = unitGraph := by
  change FinVertexLabeledGraph.mk 0 _ = FinVertexLabeledGraph.mk 0 _
  congr 1; change LabeledGraph.mk _ _ = LabeledGraph.mk _ _; congr 1
  funext v; exact Fin.elim0 v

private theorem mapLabels_atom (σ : Atom → Atom) (a : Atom) :
    mapLabels σ (atomGraph a) = atomGraph (σ a) := rfl

private theorem mapLabels_par (σ : Atom → Atom) (G H : Graph) :
    mapLabels σ (parGraph G H) = parGraph (mapLabels σ G) (mapLabels σ H) := by
  change FinVertexLabeledGraph.mk (G.card + H.card) _ = FinVertexLabeledGraph.mk (G.card + H.card) _
  congr 1; change LabeledGraph.mk _ _ = LabeledGraph.mk _ _; congr 1
  funext v
  change σ (Sum.elim G.label H.label (finSumFinEquiv.symm v)) =
    Sum.elim (fun x ↦ σ (G.label x)) (fun x ↦ σ (H.label x)) (finSumFinEquiv.symm v)
  cases finSumFinEquiv.symm v <;> rfl

private theorem mapLabels_tens (σ : Atom → Atom) (G H : Graph) :
    mapLabels σ (tensGraph G H) = tensGraph (mapLabels σ G) (mapLabels σ H) := by
  change FinVertexLabeledGraph.mk (G.card + H.card) _ = FinVertexLabeledGraph.mk (G.card + H.card) _
  congr 1; change LabeledGraph.mk _ _ = LabeledGraph.mk _ _; congr 1
  funext v
  change σ (Sum.elim G.label H.label (finSumFinEquiv.symm v)) =
    Sum.elim (fun x ↦ σ (G.label x)) (fun x ↦ σ (H.label x)) (finSumFinEquiv.symm v)
  cases finSumFinEquiv.symm v <;> rfl

private theorem mapLabels_plug (σ : Atom → Atom) (C : Graph) (R : Set (Fin C.card)) (A : Graph) :
    mapLabels σ (contextPlug C R A) = contextPlug (mapLabels σ C) R (mapLabels σ A) := by
  change FinVertexLabeledGraph.mk (C.card + A.card) _ = FinVertexLabeledGraph.mk (C.card + A.card) _
  congr 1; change LabeledGraph.mk _ _ = LabeledGraph.mk _ _; congr 1
  funext v
  change σ (Sum.elim C.label A.label (finSumFinEquiv.symm v)) =
    Sum.elim (fun x ↦ σ (C.label x)) (fun x ↦ σ (A.label x)) (finSumFinEquiv.symm v)
  cases finSumFinEquiv.symm v <;> rfl

private theorem mapLabels_compose (σ : Atom → Atom) {n : ℕ} (Q : SimpleGraph (Fin n))
    (M : Fin n → Graph) :
    mapLabels σ (skeletonCompose Q M) = skeletonCompose Q (fun i ↦ mapLabels σ (M i)) := by
  change FinVertexLabeledGraph.mk (∑ i : Fin n, (M i).card) _ =
    FinVertexLabeledGraph.mk (∑ i : Fin n, (M i).card) _
  congr 1

private theorem mapLabels_dual (σ : Atom → Atom) (hσ : ∀ a, σ (atomDual a) = atomDual (σ a))
    (G : Graph) : mapLabels σ (dualGraph G) = dualGraph (mapLabels σ G) := by
  change FinVertexLabeledGraph.mk G.card _ = FinVertexLabeledGraph.mk G.card _
  congr 1; change LabeledGraph.mk _ _ = LabeledGraph.mk _ _; congr 1
  funext v; exact hσ (G.label v)

private theorem derives_GS_mapLabels (σ : Atom → Atom) (hσ : ∀ a, σ (atomDual a) = atomDual (σ a))
    {G H : Graph} (d : Derives GS G H) : Derives GS (mapLabels σ G) (mapLabels σ H) := by
  rcases d with ⟨d⟩
  induction d with
  | id G => exact OpenDerives.refl GS (mapLabels σ G)
  | iso e => exact OpenDerives.of_iso (mapLabelsIso σ e)
  | step r hr hab =>
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
      rw [mapLabels_unit, mapLabels_par, mapLabels_atom, mapLabels_atom, hσ]
      exact OpenDerives.of_step (by simp [GS_eq]) (aidr_iff.mpr ⟨σ a, rfl, rfl⟩)
    · rcases ssdr_iff.mp hab with ⟨B₀, S₀, A₀, hS₀, hA₀, rfl, rfl⟩
      rw [mapLabels_plug, mapLabels_par]
      exact OpenDerives.of_step (by simp [GS_eq])
        (ssdr_iff.mpr ⟨mapLabels σ B₀, S₀, mapLabels σ A₀, hS₀, hA₀, rfl, rfl⟩)
    · rcases pdr_iff.mp hab with ⟨n, P, M, N, hn, hP, hM, rfl, rfl⟩
      rw [mapLabels_par, mapLabels_compose, mapLabels_compose]
      have hL : mapLabels σ (bigTensGraph (fun i ↦ parGraph (M i) (N i))) =
          bigTensGraph (fun i ↦ parGraph (mapLabels σ (M i)) (mapLabels σ (N i))) := by
        change mapLabels σ (skeletonCompose ⊤ (fun i ↦ parGraph (M i) (N i))) = _
        rw [mapLabels_compose]; congr 1; funext i; exact mapLabels_par σ (M i) (N i)
      rw [hL]
      exact OpenDerives.of_step (by simp [GS_eq])
        (pdr_iff.mpr ⟨n, P, fun i ↦ mapLabels σ (M i), fun i ↦ mapLabels σ (N i),
          hn, hP, hM, rfl, rfl⟩)
  | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | compose Q _ ih => rw [mapLabels_compose, mapLabels_compose]; exact OpenDerives.compose Q ih

private theorem proves_GS_mapLabels (σ : Atom → Atom) (hσ : ∀ a, σ (atomDual a) = atomDual (σ a))
    {G : Graph} (h : Proves GS G) : Proves GS (mapLabels σ G) := by
  have hd := derives_GS_mapLabels σ hσ h
  rwa [mapLabels_unit] at hd

private theorem not_proves_prime_atoms {n : ℕ} (hn : 4 ≤ n) (P : SimpleGraph (Fin n))
    (hP : P.IsPrimeGraph) (f : Fin n → Atom) :
    ¬ Proves GS (skeletonCompose P (fun i ↦ atomGraph (f i))) := by
  intro h
  rcases (cor_prime hn P hP (fun i ↦ atomGraph (f i))
      (fun i ↦ by
        change 0 < (FinVertexLabeledGraph.single (f i)).card
        rw [FinVertexLabeledGraph.single_card]; omega)).mp h with ⟨i, hi, _⟩
  exact not_proves_of_card_one (FinVertexLabeledGraph.single_card (f i)) hi

private theorem modus_ponens_GS {A B : Graph} (hA : Proves GS A) (hAB : Proves GS (impGraph A B)) :
    Proves GS B :=
  (cor_gs_sgs B).mp
    ((OpenProves.mono (systemGS_subset_systemSGS atomDual) hA).trans
      ((cor_deduction_iff A B).mp hAB))

private theorem contrapositive_GS {A B : Graph} (hAB : Proves GS (impGraph A B)) :
    Proves GS (impGraph (dualGraph B) (dualGraph A)) := by
  have hEq : impGraph (dualGraph B) (dualGraph A) = parGraph B (dualGraph A) := by
    change parGraph ((B.dual atomDual).dual atomDual) (dualGraph A) = _
    rw [FinVertexLabeledGraph.dual_dual atomDual_involutive]
  rw [hEq]
  exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parComm hAB

private theorem seqDeriv_GS_card_le {H G : Graph} (d : SeqDeriv GS H G) : H.card ≤ G.card := by
  induction d with
  | iso hIso => exact le_of_eq (card_eq_of_equiv hIso)
  | snoc _ hs ih =>
    have hlt := SeqStep.graphSizeLT_GS hs
    rw [graphSizeLT_iff] at hlt
    rcases hlt with h1 | ⟨h1, _⟩ <;> omega

private theorem seqDeriv_GS_complEdge_le {H G : Graph} (d : SeqDeriv GS H G)
    (hcard : H.card = G.card) : H.complEdgeCount ≤ G.complEdgeCount := by
  induction d with
  | iso hIso =>
    rcases hIso with ⟨e⟩
    exact le_of_eq (FinVertexLabeledGraph.complEdgeCount_eq_of_iso e)
  | snoc d' hs ih =>
    have h1 := seqDeriv_GS_card_le d'
    have hlt := SeqStep.graphSizeLT_GS hs
    rw [graphSizeLT_iff] at hlt
    rcases hlt with h2 | ⟨h2, h3⟩
    · omega
    · have ih' := ih (by omega); omega

/-- Section 4 example `eq:exa4`: the self-dual graph `A₄ = P₄(a, ā, ā, a)` is not provable in
`GS` (by consistency `cor:consistency`). -/
public theorem exa_A4_not_proves : ¬ Proves GS graphExA4 := by
  intro h
  have hpos : 0 < graphExA4.card := by rw [graphExA4_def, P4Graph_card]; omega
  rcases exa_A4_self_dual with ⟨e⟩
  exact cor_consistency graphExA4 hpos h (OpenProves.of_iso e.symm h)

/-- Section 4 example `eq:exa1`: the graph `A₂ = P₄(b, ā, b̄, a)` is not provable in `GS`. -/
public theorem exa_A2_not_proves : ¬ Proves GS graphExA2 := by
  have hEq : graphExA2 =
      skeletonCompose (pathGraph 4)
        (fun i ↦ atomGraph (![litB, atomDual litA, atomDual litB, litA] i)) := by
    rw [graphExA2_def, P4Graph_def]; congr 1; funext i; fin_cases i <;> rfl
  rw [hEq]
  exact not_proves_prime_atoms le_rfl (pathGraph 4) isPrimeGraph_pathGraph_four _

/-- Section 4 example `eq:exa1`: the graph `A₃ = (ā ⊗ b) ⅋ (a ⊗ b̄)` is not provable in `GS`. -/
public theorem exa_A3_not_proves : ¬ Proves GS graphExA3 := by
  classical
  intro h
  rcases lem_splitting_tens h with ⟨C, R, K_a, K_nb, d, ha, hnb, _⟩
  rcases lem_splitting_atom ha with ⟨C₁, R₁, da, _⟩
  rcases lem_splitting_atom hnb with ⟨C₂, R₂, dnb, _⟩
  have hKa : 1 ≤ K_a.card := by
    have hle := seqDeriv_GS_card_le (seqDeriv_iff_derives.mpr da)
    have hc : (contextPlug C₁ R₁ (atomGraph (atomDual litA))).card = C₁.card + 1 :=
      FinVertexLabeledGraph.plug_card _ _ _
    omega
  have hKnb : 1 ≤ K_nb.card := by
    have hle := seqDeriv_GS_card_le (seqDeriv_iff_derives.mpr dnb)
    have hc : (contextPlug C₂ R₂ (atomGraph (atomDual (atomDual litB)))).card = C₂.card + 1 :=
      FinVertexLabeledGraph.plug_card _ _ _
    omega
  have hdle := seqDeriv_GS_card_le (seqDeriv_iff_derives.mpr d)
  have hLHS : (contextPlug C R (parGraph K_a K_nb)).card = C.card + (K_a.card + K_nb.card) := by
    change (FinVertexLabeledGraph.plug C R (FinVertexLabeledGraph.par K_a K_nb)).card = _
    rw [FinVertexLabeledGraph.plug_card, FinVertexLabeledGraph.par_card]
  have hRHS : (tensGraph (atomGraph (atomDual litA)) (atomGraph litB)).card = 2 := by
    change (FinVertexLabeledGraph.tens (FinVertexLabeledGraph.single (atomDual litA))
      (FinVertexLabeledGraph.single litB)).card = 2
    rw [FinVertexLabeledGraph.tens_card, FinVertexLabeledGraph.single_card,
      FinVertexLabeledGraph.single_card]
  have hC0 : C.card = 0 := by omega
  have hKa1 : K_a.card = 1 := by omega
  have hKnb1 : K_nb.card = 1 := by omega
  have hCEle := seqDeriv_GS_complEdge_le (seqDeriv_iff_derives.mpr d) (by omega)
  have hCE1 : 1 ≤ (contextPlug C R (parGraph K_a K_nb)).complEdgeCount := by
    change 1 ≤ FinVertexLabeledGraph.complEdgeCount (contextPlug C R (parGraph K_a K_nb))
    have hCEeq := FinVertexLabeledGraph.complEdgeCount_eq_of_iso
      (plugZeroCardIso (X := parGraph K_a K_nb) (R := R) hC0)
    rw [hCEeq, FinVertexLabeledGraph.complEdgeCount_def, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card]
    let ePar := FinVertexLabeledGraph.parIso K_a K_nb
    let u₀ : Fin (parGraph K_a K_nb).card :=
      ePar.symm (.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hKa⟩)
    let v₀ : Fin (parGraph K_a K_nb).card :=
      ePar.symm (.inr ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hKnb⟩)
    have hne : (parGraph K_a K_nb).graphᶜ.Adj u₀ v₀ := by
      rw [compl_adj]
      refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
      · have h := ePar.symm.injective heq; cases h
      · have h1 := ePar.map_adj_iff.mpr hadj
        rw [ePar.apply_symm_apply, ePar.apply_symm_apply] at h1
        simp at h1
    exact Finset.card_pos.mpr ⟨s(u₀, v₀), mem_edgeFinset.mpr hne⟩
  have hCE0 : (tensGraph (atomGraph (atomDual litA)) (atomGraph litB)).complEdgeCount = 0 := by
    change FinVertexLabeledGraph.complEdgeCount
      (tensGraph (atomGraph (atomDual litA)) (atomGraph litB)) = 0
    rw [FinVertexLabeledGraph.complEdgeCount_def, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, compl_adj] at he
      rcases he with ⟨huv, hnot⟩
      apply hnot
      let eT := FinVertexLabeledGraph.tensIso (atomGraph (atomDual litA)) (atomGraph litB)
      rw [← eT.map_adj_iff]
      rcases h1 : eT u with u1 | u2 <;> rcases h2 : eT v with v1 | v2
      · exfalso; apply huv
        have hu1 : u1.1 < 1 := u1.isLt
        have hv1 : v1.1 < 1 := v1.isLt
        have hu : u1 = v1 := Fin.ext (by omega)
        subst hu; exact eT.injective (h1.trans h2.symm)
      · exact LabeledGraph.tens_adj_inl_inr _ _ _ _
      · exact LabeledGraph.tens_adj_inr_inl _ _ _ _
      · exfalso; apply huv
        have hu2 : u2.1 < 1 := u2.isLt
        have hv2 : v2.1 < 1 := v2.isLt
        have hu : u2 = v2 := Fin.ext (by omega)
        subst hu; exact eT.injective (h1.trans h2.symm)
  omega

/-- Section 4 example (`eq:exa1`): `A₁ ⊸ A₂` is not provable in `GS`. -/
public theorem exa_A1_imp_A2_not_proves : ¬ Proves GS (impGraph graphExA1 graphExA2) :=
  fun h ↦ exa_A2_not_proves (modus_ponens_GS exa_A1_proves h)

/-- Section 4 example (`eq:exa1`): `A₂ ⊸ A₃` is not provable in `GS`. -/
public theorem exa_A2_imp_A3_not_proves : ¬ Proves GS (impGraph graphExA2 graphExA3) := by
  intro h
  let f : AtomVar → Atom := fun v ↦ if v = varB then litA else .pos v
  let σ : Atom → Atom := fun
    | .pos v => f v
    | .neg v => atomDual (f v)
  have hσ : ∀ a : Atom, σ (atomDual a) = atomDual (σ a) := fun a ↦ by cases a <;> simp [σ]
  have hCont := proves_GS_mapLabels σ hσ (contrapositive_GS h)
  change Proves GS (mapLabels σ (parGraph (dualGraph (dualGraph graphExA3))
    (dualGraph graphExA2))) at hCont
  rw [mapLabels_par, mapLabels_dual σ hσ, mapLabels_dual σ hσ, mapLabels_dual σ hσ] at hCont
  have hσ_a : σ litA = litA := rfl
  have hσ_na : σ (atomDual litA) = atomDual litA := rfl
  have hσ_b : σ litB = litA := rfl
  have hσ_nb : σ (atomDual litB) = atomDual litA := rfl
  have hA3 : Proves GS (dualGraph (mapLabels σ graphExA3)) := by
    have hEq : dualGraph (mapLabels σ graphExA3) =
        tensGraph (parGraph (atomGraph litA) (atomGraph (atomDual litA)))
          (parGraph (atomGraph (atomDual litA)) (atomGraph litA)) := by
      rw [graphExA3_def, mapLabels_par, mapLabels_tens, mapLabels_tens,
        mapLabels_atom, mapLabels_atom, mapLabels_atom, mapLabels_atom,
        hσ_na, hσ_b, hσ_a, hσ_nb]
      change (FinVertexLabeledGraph.par _ _).dual atomDual = _
      rw [FinVertexLabeledGraph.dual_par, FinVertexLabeledGraph.dual_tens,
        FinVertexLabeledGraph.dual_tens]
      change tensGraph
        (parGraph (dualGraph (atomGraph (atomDual litA))) (dualGraph (atomGraph litA)))
        (parGraph (dualGraph (atomGraph litA)) (dualGraph (atomGraph (atomDual litA)))) = _
      rw [dual_atomGraph, dual_atomGraph, atomDual_dual]
    rw [hEq]
    have h1 : Proves GS (parGraph (atomGraph (atomDual litA)) (atomGraph litA)) :=
      OpenDerives.of_step (by simp [GS_eq]) (aidr_iff.mpr ⟨litA, rfl, rfl⟩)
    exact proves_tens_of_proves (OpenProves.of_iso FinVertexLabeledGraph.Iso.parComm h1) h1
  have hA2 : Proves GS (dualGraph (mapLabels σ graphExA2)) := modus_ponens_GS hA3 hCont
  have hEq2 : dualGraph (mapLabels σ graphExA2) =
      skeletonCompose (pathGraph 4)ᶜ
        (fun i ↦ atomGraph (![atomDual litA, litA, litA, atomDual litA] i)) := by
    rw [graphExA2_def, P4Graph_def, mapLabels_compose]
    change (FinVertexLabeledGraph.compose _ _).dual atomDual = _
    rw [FinVertexLabeledGraph.dual_compose]
    congr 1; funext i
    fin_cases i
    · change dualGraph (mapLabels σ (atomGraph litB)) = atomGraph (atomDual litA)
      rw [mapLabels_atom, hσ_b, dual_atomGraph]
    · change dualGraph (mapLabels σ (atomGraph (atomDual litA))) = atomGraph litA
      rw [mapLabels_atom, hσ_na, dual_atomGraph, atomDual_dual]
    · change dualGraph (mapLabels σ (atomGraph (atomDual litB))) = atomGraph litA
      rw [mapLabels_atom, hσ_nb, dual_atomGraph, atomDual_dual]
    · change dualGraph (mapLabels σ (atomGraph litA)) = atomGraph (atomDual litA)
      rw [mapLabels_atom, hσ_a, dual_atomGraph]
  rw [hEq2] at hA2
  exact not_proves_prime_atoms le_rfl (pathGraph 4)ᶜ
    (isPrimeGraph_compl.mpr isPrimeGraph_pathGraph_four) _ hA2

/-- Introduction example `eq:introex` (invalid implication):
`⊬_{GS} P₄(a, b, c, d) ⊸ ((a ⊗ b) ⅋ (c ⊗ d))`. -/
public theorem eq_introex_invalid : ¬ Proves GS (impGraph P4Intro formulaPIntro.toGraph) := by
  intro h
  let f : AtomVar → Atom := fun v ↦
    if v = varA then litA
    else if v = varB then atomDual litA
    else if v = varC then litB
    else if v = varD then atomDual litB
    else .pos v
  let σ : Atom → Atom := fun
    | .pos v => f v
    | .neg v => atomDual (f v)
  have hσ : ∀ a : Atom, σ (atomDual a) = atomDual (σ a) := fun a ↦ by cases a <;> simp [σ]
  have hCont := proves_GS_mapLabels σ hσ (contrapositive_GS h)
  change Proves GS (mapLabels σ (parGraph (dualGraph (dualGraph formulaPIntro.toGraph))
    (dualGraph P4Intro))) at hCont
  rw [mapLabels_par, mapLabels_dual σ hσ, mapLabels_dual σ hσ, mapLabels_dual σ hσ] at hCont
  have hσ_a : σ litA = litA := rfl
  have hσ_b : σ litB = atomDual litA := rfl
  have hσ_c : σ litC = litB := rfl
  have hσ_d : σ litD = atomDual litB := rfl
  have hPrem : Proves GS (dualGraph (mapLabels σ formulaPIntro.toGraph)) := by
    have hEq : dualGraph (mapLabels σ formulaPIntro.toGraph) =
        tensGraph (parGraph (atomGraph (atomDual litA)) (atomGraph litA))
          (parGraph (atomGraph (atomDual litB)) (atomGraph litB)) := by
      rw [formulaPIntro_def]
      change dualGraph (mapLabels σ (parGraph (tensGraph (atomGraph litA) (atomGraph litB))
        (tensGraph (atomGraph litC) (atomGraph litD)))) = _
      rw [mapLabels_par, mapLabels_tens, mapLabels_tens,
        mapLabels_atom, mapLabels_atom, mapLabels_atom, mapLabels_atom,
        hσ_a, hσ_b, hσ_c, hσ_d]
      change (FinVertexLabeledGraph.par _ _).dual atomDual = _
      rw [FinVertexLabeledGraph.dual_par, FinVertexLabeledGraph.dual_tens,
        FinVertexLabeledGraph.dual_tens]
      change tensGraph
        (parGraph (dualGraph (atomGraph litA)) (dualGraph (atomGraph (atomDual litA))))
        (parGraph (dualGraph (atomGraph litB)) (dualGraph (atomGraph (atomDual litB)))) = _
      rw [dual_atomGraph, dual_atomGraph, dual_atomGraph, dual_atomGraph,
        atomDual_dual, atomDual_dual]
    rw [hEq]
    exact proves_tens_of_proves
      (OpenDerives.of_step (by simp [GS_eq]) (aidr_iff.mpr ⟨litA, rfl, rfl⟩))
      (OpenDerives.of_step (by simp [GS_eq]) (aidr_iff.mpr ⟨litB, rfl, rfl⟩))
  have hP4 : Proves GS (dualGraph (mapLabels σ P4Intro)) := modus_ponens_GS hPrem hCont
  have hEq4 : dualGraph (mapLabels σ P4Intro) =
      skeletonCompose (pathGraph 4)ᶜ
        (fun i ↦ atomGraph (![atomDual litA, litA, atomDual litB, litB] i)) := by
    rw [P4Intro_def, P4Graph_def, mapLabels_compose]
    change (FinVertexLabeledGraph.compose _ _).dual atomDual = _
    rw [FinVertexLabeledGraph.dual_compose]
    congr 1; funext i
    fin_cases i
    · change dualGraph (mapLabels σ (atomGraph litA)) = atomGraph (atomDual litA)
      rw [mapLabels_atom, hσ_a, dual_atomGraph]
    · change dualGraph (mapLabels σ (atomGraph litB)) = atomGraph litA
      rw [mapLabels_atom, hσ_b, dual_atomGraph, atomDual_dual]
    · change dualGraph (mapLabels σ (atomGraph litC)) = atomGraph (atomDual litB)
      rw [mapLabels_atom, hσ_c, dual_atomGraph]
    · change dualGraph (mapLabels σ (atomGraph litD)) = atomGraph litB
      rw [mapLabels_atom, hσ_d, dual_atomGraph, atomDual_dual]
  rw [hEq4] at hP4
  exact not_proves_prime_atoms le_rfl (pathGraph 4)ᶜ
    (isPrimeGraph_compl.mpr isPrimeGraph_pathGraph_four) _ hP4

end

end Papers.arxiv_2012_01102
