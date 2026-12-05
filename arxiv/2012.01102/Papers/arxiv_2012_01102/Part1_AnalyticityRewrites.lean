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

public import Papers.arxiv_2012_01102.Part1_AnalyticitySteps

/-!
# Section 8 Analyticity Rewriting Machinery

Sequential `GS+` derivations (`GSplusStep`, `GSplusChain`), zero-introduction `lem:g` chains,
`badMultiset` propagation, prime-module factorization of `ss↓`, and single-step prime-module
commutation/elimination lemmas for Theorem `thm:anaCon` of Acclavio, Horne, and Straßburger (2022),
*An Analytic Propositional Proof System on Graphs*.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. Explicit Sequential `GS+` Chains and Measure -/

/-- An explicit single sequential inference step in `GS+ = {ai↓, ss↓, p↓, ss↑}` carrying its
context, active rule data, and endpoint isomorphisms. -/
public inductive GSplusStep : Graph → Graph → Type
  | aidrStep (C : Graph) (R : Set (Fin C.card)) (a : Atom) {H' H : Graph}
      (e1 : GraphIso H' C)
      (e2 : GraphIso H (contextPlug C R (parGraph (atomGraph (atomDual a)) (atomGraph a)))) :
      GSplusStep H' H
  | ssdrStep (C : Graph) (R : Set (Fin C.card)) (B : Graph) (S : Set (Fin B.card)) (A : Graph)
      (hS : S.Nonempty) (hA : 0 < A.card) {H' H : Graph}
      (e1 : GraphIso H' (contextPlug C R (contextPlug B S A)))
      (e2 : GraphIso H (contextPlug C R (parGraph B A))) :
      GSplusStep H' H
  | ssurStep (C : Graph) (R : Set (Fin C.card)) (B : Graph) (S : Set (Fin B.card)) (A : Graph)
      (hS : S ≠ Set.univ) (hA : 0 < A.card) {H' H : Graph}
      (e1 : GraphIso H' (contextPlug C R (tensGraph B A)))
      (e2 : GraphIso H (contextPlug C R (contextPlug B S A))) :
      GSplusStep H' H
  | pdrStep (C : Graph) (R : Set (Fin C.card)) {n : ℕ} (Q : SimpleGraph (Fin n))
      (M N : Fin n → Graph) (hn : 4 ≤ n) (hQ : Q.IsPrimeGraph) (hM : ∀ i, 0 < (M i).card)
      {H' H : Graph}
      (e1 : GraphIso H' (contextPlug C R (bigTensGraph fun i ↦ parGraph (M i) (N i))))
      (e2 : GraphIso H
        (contextPlug C R (parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N)))) :
      GSplusStep H' H

/-- Bad prime connector multiset introduced going bottom-up by a single `GS+` step. -/
@[expose] public noncomputable def GSplusStep.intro (G : Graph) :
    {H' H : Graph} → GSplusStep H' H → Multiset ℕ
  | _, _, .aidrStep _ _ _ _ _ => 0
  | _, _, .ssdrStep _ _ B S _ _ _ _ _ => ssdrBadIntro G B S
  | _, _, .ssurStep _ _ _ _ _ _ _ _ _ => 0
  | _, _, .pdrStep _ _ _ _ _ _ _ _ _ _ => 0

@[simp] public theorem GSplusStep.intro_aidrStep (G C : Graph) (R : Set (Fin C.card)) (a : Atom)
    {H' H : Graph} (e1 : GraphIso H' C)
    (e2 : GraphIso H (contextPlug C R (parGraph (atomGraph (atomDual a)) (atomGraph a)))) :
    (GSplusStep.aidrStep C R a e1 e2).intro G = 0 := rfl

@[simp] public theorem GSplusStep.intro_ssdrStep (G C : Graph) (R : Set (Fin C.card)) (B : Graph)
    (S : Set (Fin B.card)) (A : Graph) (hS : S.Nonempty) (hA : 0 < A.card) {H' H : Graph}
    (e1 : GraphIso H' (contextPlug C R (contextPlug B S A)))
    (e2 : GraphIso H (contextPlug C R (parGraph B A))) :
    (GSplusStep.ssdrStep C R B S A hS hA e1 e2).intro G = ssdrBadIntro G B S := rfl

@[simp] public theorem GSplusStep.intro_ssurStep (G C : Graph) (R : Set (Fin C.card)) (B : Graph)
    (S : Set (Fin B.card)) (A : Graph) (hS : S ≠ Set.univ) (hA : 0 < A.card) {H' H : Graph}
    (e1 : GraphIso H' (contextPlug C R (tensGraph B A)))
    (e2 : GraphIso H (contextPlug C R (contextPlug B S A))) :
    (GSplusStep.ssurStep C R B S A hS hA e1 e2).intro G = 0 := rfl

@[simp] public theorem GSplusStep.intro_pdrStep (G C : Graph) (R : Set (Fin C.card)) {n : ℕ}
    (Q : SimpleGraph (Fin n)) (M N : Fin n → Graph) (hn : 4 ≤ n) (hQ : Q.IsPrimeGraph)
    (hM : ∀ i, 0 < (M i).card) {H' H : Graph}
    (e1 : GraphIso H' (contextPlug C R (bigTensGraph fun i ↦ parGraph (M i) (N i))))
    (e2 : GraphIso H (contextPlug C R (parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N)))) :
    (GSplusStep.pdrStep C R Q M N hn hQ hM e1 e2).intro G = 0 := rfl

/-- Transport a `GSplusStep` along endpoint isomorphisms. -/
@[expose] public def GSplusStep.iso {H₁' H₁ H₂ H₂' : Graph} (eL : GraphIso H₁' H₁)
    (s : GSplusStep H₁ H₂) (eR : GraphIso H₂ H₂') : GSplusStep H₁' H₂' :=
  match s with
  | .aidrStep C R a e1 e2 => .aidrStep C R a (eL.trans e1) (eR.symm.trans e2)
  | .ssdrStep C R B S A hS hA e1 e2 => .ssdrStep C R B S A hS hA (eL.trans e1) (eR.symm.trans e2)
  | .ssurStep C R B S A hS hA e1 e2 => .ssurStep C R B S A hS hA (eL.trans e1) (eR.symm.trans e2)
  | .pdrStep C R Q M N hn hQ hM e1 e2 =>
      .pdrStep C R Q M N hn hQ hM (eL.trans e1) (eR.symm.trans e2)

@[simp] public theorem GSplusStep.intro_iso (G : Graph) {H₁' H₁ H₂ H₂' : Graph}
    (eL : GraphIso H₁' H₁) (s : GSplusStep H₁ H₂) (eR : GraphIso H₂ H₂') :
    (s.iso eL eR).intro G = s.intro G := by
  cases s <;> rfl

/-- Plug a `GSplusStep` into an outer context `C₀[·]_{R₀}`. -/
@[expose] public def GSplusStep.plug (C₀ : Graph) (R₀ : Set (Fin C₀.card)) {H' H : Graph}
    (s : GSplusStep H' H) : GSplusStep (contextPlug C₀ R₀ H') (contextPlug C₀ R₀ H) :=
  let liftIso {C X Y : Graph} (R : Set (Fin C.card)) (e : GraphIso X (contextPlug C R Y)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₀) e (fun _ ↦ Iff.rfl)).trans
      (plugAssocIso C₀ C R₀ R Y)
  let liftR {C : Graph} (R : Set (Fin C.card)) : Set (Fin (contextPlug C₀ R₀ C).card) :=
    {v | match finSumFinEquiv.symm v with | .inl x => x ∈ R₀ | .inr y => y ∈ R}
  match s with
  | .aidrStep C R a e1 e2 =>
    .aidrStep (contextPlug C₀ R₀ C) (liftR R) a
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl C₀) e1 (fun _ ↦ Iff.rfl))
      (liftIso R e2)
  | .ssdrStep C R B S A hS hA e1 e2 =>
    .ssdrStep (contextPlug C₀ R₀ C) (liftR R) B S A hS hA (liftIso R e1) (liftIso R e2)
  | .ssurStep C R B S A hS hA e1 e2 =>
    .ssurStep (contextPlug C₀ R₀ C) (liftR R) B S A hS hA (liftIso R e1) (liftIso R e2)
  | .pdrStep C R Q M N hn hQ hM e1 e2 =>
    .pdrStep (contextPlug C₀ R₀ C) (liftR R) Q M N hn hQ hM (liftIso R e1) (liftIso R e2)

@[simp] public theorem GSplusStep.intro_plug (G C₀ : Graph) (R₀ : Set (Fin C₀.card))
    {H' H : Graph} (s : GSplusStep H' H) :
    (s.plug C₀ R₀).intro G = s.intro G := by
  cases s <;> rfl

/-- Explicit sequential `GS+` derivation chain (`snoc` form). -/
public inductive GSplusChain (H₁ : Graph) : Graph → Type
  | iso {H₂ : Graph} (e : GraphIso H₁ H₂) : GSplusChain H₁ H₂
  | snoc {H₂ H₃ : Graph} (c : GSplusChain H₁ H₂) (s : GSplusStep H₂ H₃) : GSplusChain H₁ H₃

/-- Number of sequential inference steps in a `GSplusChain`. -/
@[expose] public def GSplusChain.length {H₁ : Graph} : {H₂ : Graph} → GSplusChain H₁ H₂ → ℕ
  | _, .iso _ => 0
  | _, .snoc c _ => c.length + 1

/-- Total multiset of bad prime connectors introduced by all `ss↓` steps in a `GSplusChain`. -/
@[expose] public noncomputable def GSplusChain.measure (G : Graph) {H₁ : Graph} :
    {H₂ : Graph} → GSplusChain H₁ H₂ → Multiset ℕ
  | _, .iso _ => 0
  | _, .snoc c s => c.measure G + s.intro G

@[simp] public theorem GSplusChain.measure_iso (G : Graph) {H₁ H₂ : Graph} (e : GraphIso H₁ H₂) :
    (GSplusChain.iso e).measure G = 0 := rfl

@[simp] public theorem GSplusChain.measure_snoc (G : Graph) {H₁ H₂ H₃ : Graph}
    (c : GSplusChain H₁ H₂) (s : GSplusStep H₂ H₃) :
    (GSplusChain.snoc c s).measure G = c.measure G + s.intro G := rfl

/-- Reflexive `GSplusChain`. -/
@[expose] public def GSplusChain.refl (H : Graph) : GSplusChain H H :=
  .iso (SimpleGraph.FinVertexLabeledGraph.Iso.refl H)

@[simp] public theorem GSplusChain.measure_refl (G H : Graph) :
    (GSplusChain.refl H).measure G = 0 := rfl

/-- Single-step `GSplusChain`. -/
@[expose] public def GSplusChain.single {H₁ H₂ : Graph} (s : GSplusStep H₁ H₂) :
    GSplusChain H₁ H₂ :=
  .snoc (.refl H₁) s

@[simp] public theorem GSplusChain.measure_single (G : Graph) {H₁ H₂ : Graph}
    (s : GSplusStep H₁ H₂) : (GSplusChain.single s).measure G = s.intro G := by
  simp [GSplusChain.single, GSplusChain.refl]

/-- Transport a `GSplusChain` on the left by an isomorphism. -/
@[expose] public def GSplusChain.isoLeft {H₁' H₁ : Graph} (e : GraphIso H₁' H₁) :
    {H₂ : Graph} → GSplusChain H₁ H₂ → GSplusChain H₁' H₂
  | _, .iso e' => .iso (e.trans e')
  | _, .snoc c s => .snoc (c.isoLeft e) s

/-- Transport a `GSplusChain` on the right by an isomorphism. -/
@[expose] public def GSplusChain.isoRight {H₁ H₂ H₂' : Graph} :
    GSplusChain H₁ H₂ → GraphIso H₂ H₂' → GSplusChain H₁ H₂'
  | .iso e', e => .iso (e'.trans e)
  | .snoc c s, e => .snoc c (s.iso (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) e)

@[simp] public theorem GSplusChain.measure_isoLeft (G : Graph) {H₁' H₁ H₂ : Graph}
    (e : GraphIso H₁' H₁) (c : GSplusChain H₁ H₂) :
    (c.isoLeft e).measure G = c.measure G := by
  induction c with
  | iso _ => rfl
  | snoc _ _ ih => simp [GSplusChain.isoLeft, ih]

@[simp] public theorem GSplusChain.measure_isoRight (G : Graph) {H₁ H₂ H₂' : Graph}
    (c : GSplusChain H₁ H₂) (e : GraphIso H₂ H₂') :
    (c.isoRight e).measure G = c.measure G := by
  cases c <;> simp [GSplusChain.isoRight]

@[simp] public theorem GSplusChain.length_isoLeft {H₁' H₁ H₂ : Graph}
    (e : GraphIso H₁' H₁) (c : GSplusChain H₁ H₂) : (c.isoLeft e).length = c.length := by
  induction c with
  | iso _ => rfl
  | snoc _ _ ih => simp [GSplusChain.isoLeft, GSplusChain.length, ih]

@[simp] public theorem GSplusChain.length_isoRight {H₁ H₂ H₂' : Graph}
    (c : GSplusChain H₁ H₂) (e : GraphIso H₂ H₂') : (c.isoRight e).length = c.length := by
  cases c <;> simp [GSplusChain.isoRight, GSplusChain.length]

/-- Concatenate two `GSplusChain`s. -/
@[expose] public def GSplusChain.append {H₁ H₂ : Graph} (c₁ : GSplusChain H₁ H₂) :
    {H₃ : Graph} → GSplusChain H₂ H₃ → GSplusChain H₁ H₃
  | _, .iso e => c₁.isoRight e
  | _, .snoc c₂ s => .snoc (c₁.append c₂) s

@[simp] public theorem GSplusChain.measure_append (G : Graph) {H₁ H₂ H₃ : Graph}
    (c₁ : GSplusChain H₁ H₂) (c₂ : GSplusChain H₂ H₃) :
    (c₁.append c₂).measure G = c₁.measure G + c₂.measure G := by
  induction c₂ with
  | iso e => simp [GSplusChain.append]
  | snoc _ _ ih => simp [GSplusChain.append, ih, add_assoc]

/-- Plug a `GSplusChain` into an outer context `C[·]_R`. -/
@[expose] public def GSplusChain.plug (C : Graph) (R : Set (Fin C.card)) {H₁ : Graph} :
    {H₂ : Graph} → GSplusChain H₁ H₂ → GSplusChain (contextPlug C R H₁) (contextPlug C R H₂)
  | _, .iso e =>
    .iso (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) e (fun _ ↦ Iff.rfl))
  | _, .snoc c s => .snoc (c.plug C R) (s.plug C R)

@[simp] public theorem GSplusChain.measure_plug (G C : Graph) (R : Set (Fin C.card))
    {H₁ H₂ : Graph} (c : GSplusChain H₁ H₂) :
    (c.plug C R).measure G = c.measure G := by
  induction c with
  | iso _ => rfl
  | snoc _ _ ih => simp [GSplusChain.plug, ih]

/-- Lift a `GSplusChain` into a single fiber of a modular composition `Q[M]`. -/
@[expose] public def GSplusChain.composeUpdate {n : ℕ} (Q : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (i : Fin n) {X : Graph} (c : GSplusChain (M i) X) :
    GSplusChain (skeletonCompose Q M) (skeletonCompose Q (Function.update M i X)) :=
  let C := skeletonCompose Q (Function.update M i unitGraph)
  let R : Set (Fin C.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 i}
  let e1 : GraphIso (skeletonCompose Q M) (contextPlug C R (M i)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp)).trans
      (composeUpdateAsPlugIso Q M i (M i))
  let e2 : GraphIso (skeletonCompose Q (Function.update M i X)) (contextPlug C R X) :=
    composeUpdateAsPlugIso Q M i X
  ((c.plug C R).isoLeft e1).isoRight e2.symm

@[simp] public theorem GSplusChain.measure_composeUpdate (G : Graph) {n : ℕ}
    (Q : SimpleGraph (Fin n)) (M : Fin n → Graph) (i : Fin n) {X : Graph}
    (c : GSplusChain (M i) X) :
    (GSplusChain.composeUpdate Q M i c).measure G = c.measure G := by
  dsimp only [GSplusChain.composeUpdate]
  rw [GSplusChain.measure_isoRight, GSplusChain.measure_isoLeft, GSplusChain.measure_plug]

private def composePrefix {n : ℕ} (Q : SimpleGraph (Fin n)) {F H : Fin n → Graph}
    (hc : ∀ i : Fin n, GSplusChain (F i) (H i)) :
    (k : ℕ) → k ≤ n →
      GSplusChain (skeletonCompose Q F)
        (skeletonCompose Q (fun i : Fin n ↦ if i.1 < k then H i else F i))
  | 0, _ => .iso (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp))
  | k + 1, hk =>
    let idx : Fin n := ⟨k, hk⟩
    let M : Fin n → Graph := fun i ↦ if i.1 < k then H i else F i
    let hMi : M idx = F idx := by simp [M, idx]
    let hupd : Function.update M idx (H idx) =
        fun i : Fin n ↦ if i.1 < k + 1 then H i else F i := by
      funext i
      by_cases h : i = idx
      · subst h; simp [idx]
      · have hne : i.1 ≠ k := fun heq ↦ h (Fin.ext heq)
        simp only [Function.update_of_ne h, M]
        by_cases hlt : i.1 < k
        · have hlt' : i.1 < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ i.1 < k + 1 := by omega
          simp [hlt, hlt']
    (composePrefix Q hc k (Nat.le_of_succ_le hk)).append
      ((GSplusChain.composeUpdate Q M idx
        ((hc idx).isoLeft (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hMi))).isoRight
          (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hupd])))

private theorem composePrefix_measure_zero (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    {F H : Fin n → Graph} (hc : ∀ i : Fin n, GSplusChain (F i) (H i))
    (h0 : ∀ i, (hc i).measure G = 0) :
    ∀ (k : ℕ) (hk : k ≤ n), (composePrefix Q hc k hk).measure G = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp [composePrefix, composePrefix_measure_zero G Q hc h0 k (Nat.le_of_succ_le hk), h0]

/-- Lift a family of `GSplusChain`s into a modular composition `Q[F] ⟶* Q[H]`. -/
public def GSplusChain.compose {n : ℕ} (Q : SimpleGraph (Fin n)) {F H : Fin n → Graph}
    (hc : ∀ i : Fin n, GSplusChain (F i) (H i)) :
    GSplusChain (skeletonCompose Q F) (skeletonCompose Q H) :=
  (composePrefix Q hc n le_rfl).isoRight
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by congr 1; funext i; simp [i.isLt]))

/-- `GSplusChain.compose` stays at measure `0` if all fiber chains have measure `0`. -/
public theorem GSplusChain.measure_compose_eq_zero (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    {F H : Fin n → Graph} (hc : ∀ i : Fin n, GSplusChain (F i) (H i))
    (h0 : ∀ i, (hc i).measure G = 0) :
    (GSplusChain.compose Q hc).measure G = 0 := by
  simp [GSplusChain.compose, composePrefix_measure_zero G Q hc h0 n le_rfl]

/-- Convert any `OpenDeriv GSplus H₁ H₂` into an explicit `GSplusChain H₁ H₂`. -/
public noncomputable def gsplusChainOfOpenDeriv {H₁ H₂ : Graph} (d : Derivation GSplus H₁ H₂) :
    GSplusChain H₁ H₂ := by
  induction d with
  | id H => exact GSplusChain.refl H
  | iso e => exact GSplusChain.iso e
  | step r hr hab =>
    have hmem : r = ssur ∨ r = aidr ∨ r = ssdr ∨ r = pdr := by
      simpa [GSplus_eq, GS_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_assoc] using hr
    let eEmp (X : Graph) : GraphIso X (contextPlug unitGraph ∅ X) :=
      ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph X).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar X)).symm
    by_cases h1 : r = aidr
    · subst h1
      have h' := aidr_iff.mp hab
      let a := Classical.choose h'
      have ha := Classical.choose_spec h'
      exact .single (.aidrStep unitGraph ∅ a
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq ha.1)
        ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq ha.2).trans (eEmp _)))
    · by_cases h2 : r = ssdr
      · subst h2
        have h' := ssdr_iff.mp hab
        let B := Classical.choose h'
        let S := Classical.choose (Classical.choose_spec h')
        let A := Classical.choose (Classical.choose_spec (Classical.choose_spec h'))
        have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))
        exact .single (.ssdrStep unitGraph ∅ B S A hs.1 hs.2.1
          ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hs.2.2.1).trans (eEmp _))
          ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hs.2.2.2).trans (eEmp _)))
      · by_cases h3 : r = pdr
        · subst h3
          have h' := pdr_iff.mp hab
          let n := Classical.choose h'
          let Q := Classical.choose (Classical.choose_spec h')
          let M := Classical.choose (Classical.choose_spec (Classical.choose_spec h'))
          let N := Classical.choose
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h')))
          have hs := Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h')))
          exact .single (.pdrStep unitGraph ∅ Q M N hs.1 hs.2.1 hs.2.2.1
            ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hs.2.2.2.1).trans (eEmp _))
            ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hs.2.2.2.2).trans (eEmp _)))
        · have h4 : r = ssur := by
            rcases hmem with rfl | rfl | rfl | rfl
            · rfl
            · exact (h1 rfl).elim
            · exact (h2 rfl).elim
            · exact (h3 rfl).elim
          subst h4
          have h' := ssur_iff.mp hab
          let B := Classical.choose h'
          let S := Classical.choose (Classical.choose_spec h')
          let A := Classical.choose (Classical.choose_spec (Classical.choose_spec h'))
          have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))
          exact .single (.ssurStep unitGraph ∅ B S A hs.1 hs.2.1
            ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hs.2.2.1).trans (eEmp _))
            ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hs.2.2.2).trans (eEmp _)))
  | comp _ _ ih₁ ih₂ => exact ih₁.append ih₂
  | compose Q _ ih => exact GSplusChain.compose Q ih

/-! ### 2. Backwards `badMultiset` Bound Propagation and `OpenDeriv.AllGraphs` Conversion -/

/-- One-step backwards bound propagation for `badMultiset` along a `GSplusStep`. -/
public theorem GSplusStep.badMultiset_bound_back {G H' H : Graph} (s : GSplusStep H' H) {B : ℕ}
    (hH : ∀ x ∈ badMultiset G H, x ≤ B) (hI : ∀ x ∈ s.intro G, x ≤ B) :
    ∀ x ∈ badMultiset G H', x ≤ B := by
  cases s with
  | aidrStep C R a e1 e2 =>
    have h2 : ∀ x ∈ badMultiset G
        (contextPlug C R (parGraph (atomGraph (atomDual a)) (atomGraph a))), x ≤ B := by
      rw [← badMultiset_iso G ⟨e2⟩]; exact hH
    rw [badMultiset_plug G C R _ (by simp)] at h2
    have hC1 : ∀ x ∈ badMultiset G (contextPlug C R (atomGraph litA)), x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inl hx))
    rw [badMultiset_iso G ⟨e1⟩]
    exact badMultiset_bound_of_plug_single G C R hC1
  | ssdrStep C R B₀ S A hS hA e1 e2 =>
    have hParPos : 0 < (parGraph B₀ A).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.par B₀ A).card
      rw [SimpleGraph.FinVertexLabeledGraph.par_card]
      exact Nat.add_pos_right _ hA
    have hPlugPos : 0 < (contextPlug B₀ S A).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.plug B₀ S A).card
      rw [SimpleGraph.FinVertexLabeledGraph.plug_card]
      exact Nat.add_pos_right _ hA
    have h2 : ∀ x ∈ badMultiset G (contextPlug C R (parGraph B₀ A)), x ≤ B := by
      rw [← badMultiset_iso G ⟨e2⟩]; exact hH
    rw [badMultiset_plug G C R (parGraph B₀ A) hParPos, badMultiset_par] at h2
    have hC1 : ∀ x ∈ badMultiset G (contextPlug C R (atomGraph litA)), x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inl hx))
    have hB1 : ∀ x ∈ badMultiset G B₀, x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hx))))
    have hA1 : ∀ x ∈ badMultiset G A, x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx))))
    have hBS : ∀ x ∈ badMultiset G (contextPlug B₀ S (atomGraph litA)), x ≤ B :=
      badMultiset_plug_bound_of_ssdrBadIntro G B₀ S hB1 hI
    intro x hx
    rw [badMultiset_iso G ⟨e1⟩, badMultiset_plug G C R (contextPlug B₀ S A) hPlugPos,
      badMultiset_plug G B₀ S A hA, Multiset.mem_add] at hx
    rcases hx with hC | hBA
    · exact hC1 x hC
    · rcases Multiset.mem_add.mp hBA with hB' | hA'
      · exact hBS x hB'
      · exact hA1 x hA'
  | ssurStep C R B₀ S A hS hA e1 e2 =>
    have hPlugPos : 0 < (contextPlug B₀ S A).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.plug B₀ S A).card
      rw [SimpleGraph.FinVertexLabeledGraph.plug_card]
      exact Nat.add_pos_right _ hA
    have hTensPos : 0 < (tensGraph B₀ A).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.tens B₀ A).card
      rw [SimpleGraph.FinVertexLabeledGraph.tens_card]
      exact Nat.add_pos_right _ hA
    have h2 : ∀ x ∈ badMultiset G (contextPlug C R (contextPlug B₀ S A)), x ≤ B := by
      rw [← badMultiset_iso G ⟨e2⟩]; exact hH
    rw [badMultiset_plug G C R (contextPlug B₀ S A) hPlugPos,
      badMultiset_plug G B₀ S A hA] at h2
    have hC1 : ∀ x ∈ badMultiset G (contextPlug C R (atomGraph litA)), x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inl hx))
    have hBS : ∀ x ∈ badMultiset G (contextPlug B₀ S (atomGraph litA)), x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hx))))
    have hA1 : ∀ x ∈ badMultiset G A, x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx))))
    have hB1 : ∀ x ∈ badMultiset G B₀, x ≤ B :=
      badMultiset_bound_of_plug_single G B₀ S hBS
    intro x hx
    rw [badMultiset_iso G ⟨e1⟩, badMultiset_plug G C R (tensGraph B₀ A) hTensPos,
      badMultiset_tens, Multiset.mem_add] at hx
    rcases hx with hC | hBA
    · exact hC1 x hC
    · rcases Multiset.mem_add.mp hBA with hB' | hA'
      · exact hB1 x hB'
      · exact hA1 x hA'
  | @pdrStep C R n Q M N hn hQ hM _ _ e1 e2 =>
    have hPpos : 0 < (parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N)).card := by
      have hM0 : 0 < (M ⟨0, by omega⟩).card := hM ⟨0, by omega⟩
      have hle : (M ⟨0, by omega⟩).card ≤ (skeletonCompose Qᶜ M).card := by
        change (M ⟨0, by omega⟩).card ≤ ∑ i, (M i).card
        exact Finset.single_le_sum (f := fun i ↦ (M i).card) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ _)
      change 0 < (SimpleGraph.FinVertexLabeledGraph.par (skeletonCompose Qᶜ M)
        (skeletonCompose Q N)).card
      rw [SimpleGraph.FinVertexLabeledGraph.par_card]
      exact Nat.add_pos_left (lt_of_lt_of_le hM0 hle) _
    have hTpos : 0 < (bigTensGraph fun i ↦ parGraph (M i) (N i)).card := by
      have hM0 : 0 < (M ⟨0, by omega⟩).card := hM ⟨0, by omega⟩
      have hle : (parGraph (M ⟨0, by omega⟩) (N ⟨0, by omega⟩)).card ≤
          (bigTensGraph fun i ↦ parGraph (M i) (N i)).card := by
        change _ ≤ ∑ i, (parGraph (M i) (N i)).card
        exact Finset.single_le_sum (f := fun i ↦ (parGraph (M i) (N i)).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      have hpar : 0 < (parGraph (M ⟨0, by omega⟩) (N ⟨0, by omega⟩)).card := by
        change 0 < (SimpleGraph.FinVertexLabeledGraph.par (M ⟨0, by omega⟩) (N ⟨0, by omega⟩)).card
        rw [SimpleGraph.FinVertexLabeledGraph.par_card]
        exact Nat.add_pos_left hM0 _
      exact lt_of_lt_of_le hpar hle
    have h2 : ∀ x ∈ badMultiset G
        (contextPlug C R (parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N))), x ≤ B := by
      rw [← badMultiset_iso G ⟨e2⟩]; exact hH
    rw [badMultiset_plug G C R _ hPpos, badMultiset_par] at h2
    have hC1 : ∀ x ∈ badMultiset G (contextPlug C R (atomGraph litA)), x ≤ B :=
      fun x hx ↦ h2 x (Multiset.mem_add.mpr (Or.inl hx))
    have hMsum : ∀ x ∈ ∑ i, badMultiset G (M i), x ≤ B := fun x hx ↦
      h2 x (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr
        (Or.inl (Multiset.mem_of_le (badMultiset_sum_le_compose G Qᶜ M) hx)))))
    have hNsum : ∀ x ∈ ∑ i, badMultiset G (N i), x ≤ B := fun x hx ↦
      h2 x (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr
        (Or.inr (Multiset.mem_of_le (badMultiset_sum_le_compose G Q N) hx)))))
    have htop0 : badMultiset G ⟨n, ⟨(⊤ : SimpleGraph (Fin n)), fun _ ↦ litA⟩⟩ = 0 := by
      rw [badMultiset_eq_zero_iff]
      intro r R hr hR
      obtain ⟨f⟩ := hR.nonempty_embedding
      obtain ⟨p⟩ := (hR.isPrime.2.1.connected_compl_of_three_le (by simp; omega))
        ⟨0, by omega⟩ ⟨1, by omega⟩
      cases p with
      | @cons _ w _ hadj _ =>
        exact (hadj.2 (f.map_rel_iff.mp (f.injective.ne hadj.ne))).elim
    intro x hx
    rw [badMultiset_iso G ⟨e1⟩, badMultiset_plug G C R _ hTpos] at hx
    change x ∈ badMultiset G (contextPlug C R (atomGraph litA)) +
      badMultiset G (skeletonCompose (⊤ : SimpleGraph (Fin n))
        (fun i ↦ parGraph (M i) (N i))) at hx
    rw [badMultiset_compose_all_pos G _ _ (fun i ↦ by
        change 0 < (SimpleGraph.FinVertexLabeledGraph.par (M i) (N i)).card
        rw [SimpleGraph.FinVertexLabeledGraph.par_card]
        exact Nat.add_pos_left (hM i) _),
      htop0, zero_add] at hx
    rcases Multiset.mem_add.mp hx with hC | hSum
    · exact hC1 x hC
    · rw [Multiset.mem_sum] at hSum
      rcases hSum with ⟨i, hi, hxi⟩
      rw [badMultiset_par, Multiset.mem_add] at hxi
      rcases hxi with hM' | hN'
      · exact hMsum x (Multiset.mem_sum.mpr ⟨i, hi, hM'⟩)
      · exact hNsum x (Multiset.mem_sum.mpr ⟨i, hi, hN'⟩)

/-- If `badMultiset G H = 0` and `s.intro G = 0`, then `badMultiset G H' = 0`. -/
public theorem GSplusStep.badMultiset_zero_back {G H' H : Graph} (s : GSplusStep H' H)
    (hH : badMultiset G H = 0) (hI : s.intro G = 0) :
    badMultiset G H' = 0 := by
  have hb := s.badMultiset_bound_back (B := 0) (by rw [hH]; simp) (by rw [hI]; simp)
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have h0 := hb x hx
  have h4 := badMultiset_mem_ge_four G H' x hx
  omega

private theorem openDeriv_isoLeft_compose_isoRight_allGraphs {S : System} {P : Graph → Prop}
    (hIso : ∀ {X Y : Graph}, GraphEquiv X Y → P X → P Y)
    {n : ℕ} {Q : SimpleGraph (Fin n)} {F G : Fin n → Graph} {A B : Graph}
    (e1 : GraphIso A (skeletonCompose Q F)) (e2 : GraphIso (skeletonCompose Q G) B)
    (dFam : ∀ i, Derivation S (F i) (G i))
    (hA : P A) (hB : P B) (hd : ∀ i, (dFam i).AllGraphs P) :
    (((OpenDeriv.compose Q dFam).isoLeft e1).isoRight e2).AllGraphs P :=
  ⟨⟨⟨hA, hIso ⟨e1⟩ hA⟩, hIso ⟨e1⟩ hA, hIso ⟨e2.symm⟩ hB, hd⟩, hIso ⟨e2.symm⟩ hB, hB⟩

/-- Lifting `AllGraphs` through `OpenDeriv.plug` for an iso-invariant predicate holding on
single-vertex graphs. -/
private theorem openDeriv_plug_allGraphs {S : System} {P : Graph → Prop}
    (hIso : ∀ {X Y : Graph}, GraphEquiv X Y → P X → P Y)
    (hSingle : ∀ a : Atom, P (atomGraph a))
    (C : Graph) (R : Set (Fin C.card)) {A B : Graph} (d : Derivation S A B)
    (hd : d.AllGraphs P) (hCA : P (contextPlug C R A)) (hCB : P (contextPlug C R B)) :
    (d.plug C R).AllGraphs P := by
  refine openDeriv_isoLeft_compose_isoRight_allGraphs hIso _ _ _ hCA hCB ?_
  intro k
  rcases k with ⟨_ | k, hk⟩
  · exact hd
  · exact hSingle _

/-- Convert a `GSplusStep H' H` to an `OpenDeriv GSplus H' H` whose graphs all satisfy `P`,
given any iso-invariant predicate `P` that holds on single-vertex graphs and is hereditary under
`contextPlug C R A ↦ A`. -/
public theorem GSplusStep.toOpenDeriv_allGraphs {P : Graph → Prop}
    (hIso : ∀ {X Y : Graph}, GraphEquiv X Y → P X → P Y)
    (hSingle : ∀ a : Atom, P (atomGraph a))
    (hSub : ∀ (C : Graph) (R : Set (Fin C.card)) (X : Graph), P (contextPlug C R X) → P X)
    {H' H : Graph} (s : GSplusStep H' H) (h1 : P H') (h2 : P H) :
    ∃ d : Derivation GSplus H' H, d.AllGraphs P := by
  have hplug : ∀ (C : Graph) (R : Set (Fin C.card)) {A B : Graph} (r : Rule)
      (hr : r ∈ GSplus) (hab : r A B)
      (e1 : GraphIso H' (contextPlug C R A)) (e2 : GraphIso H (contextPlug C R B)),
      ∃ d : Derivation GSplus H' H, d.AllGraphs P := by
    intro C R A B r hr hab e1 e2
    have hCA : P (contextPlug C R A) := hIso ⟨e1⟩ h1
    have hCB : P (contextPlug C R B) := hIso ⟨e2⟩ h2
    have hA : P A := hSub C R A hCA
    have hB : P B := hSub C R B hCB
    have hd0 : ((OpenDeriv.step r hr hab).plug C R).AllGraphs P :=
      openDeriv_plug_allGraphs hIso hSingle C R (OpenDeriv.step r hr hab) ⟨hA, hB⟩ hCA hCB
    exact ⟨(((OpenDeriv.step r hr hab).plug C R).isoLeft e1).isoRight e2.symm,
      ⟨⟨h1, hCA⟩, hd0⟩, hCB, h2⟩
  cases s with
  | aidrStep C R a e1 e2 =>
    exact hplug C R aidr (by simp [GSplus_eq, GS_eq]) (aidr_iff.mpr ⟨a, rfl, rfl⟩)
      (e1.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C R).symm) e2
  | ssdrStep C R B S A hS hA e1 e2 =>
    exact hplug C R ssdr (by simp [GSplus_eq, GS_eq])
      (ssdr_iff.mpr ⟨B, S, A, hS, hA, rfl, rfl⟩) e1 e2
  | ssurStep C R B S A hS hA e1 e2 =>
    exact hplug C R ssur (by simp [GSplus_eq, GS_eq])
      (ssur_iff.mpr ⟨B, S, A, hS, hA, rfl, rfl⟩) e1 e2
  | pdrStep C R Q M N hn hQ hM e1 e2 =>
    exact hplug C R pdr (by simp [GSplus_eq, GS_eq])
      (pdr_iff.mpr ⟨_, Q, M, N, hn, hQ, hM, rfl, rfl⟩) e1 e2

/-- Convert a zero-measure `GSplusChain H₁ H₂` (ending at a graph with `badMultiset G H₂ = 0`)
into an `OpenDeriv GSplus H₁ H₂` satisfying `d.AllGraphs (fun H ↦ badMultiset G H = 0)`. -/
public theorem GSplusChain.toOpenDeriv_badMultiset_zero {G H₁ H₂ : Graph}
    (c : GSplusChain H₁ H₂) (hH₂ : badMultiset G H₂ = 0) (hm : c.measure G = 0) :
    ∃ d : Derivation GSplus H₁ H₂, d.AllGraphs (fun H ↦ badMultiset G H = 0) := by
  induction c with
  | iso e =>
    exact ⟨OpenDeriv.iso e, by
      change badMultiset G _ = 0 ∧ badMultiset G _ = 0
      rw [badMultiset_iso G ⟨e⟩]; exact ⟨hH₂, hH₂⟩⟩
  | snoc c s ih =>
    rw [GSplusChain.measure_snoc, add_eq_zero] at hm
    have hH' : badMultiset G _ = 0 := s.badMultiset_zero_back hH₂ hm.2
    obtain ⟨d1, hd1⟩ := ih hH' hm.1
    obtain ⟨d2, hd2⟩ := s.toOpenDeriv_allGraphs
      (P := fun H ↦ badMultiset G H = 0)
      (fun hXY hX ↦ by rw [← badMultiset_iso G hXY]; exact hX)
      (fun a ↦ by
        rw [badMultiset_eq_zero_iff]
        intro n P hn hP
        obtain ⟨f⟩ := hP.nonempty_embedding
        have hle := Fintype.card_le_of_injective f f.injective
        rw [Fintype.card_fin, Fintype.card_fin] at hle
        change n ≤ 1 at hle
        omega)
      (fun C R X hCX ↦ by
        by_cases hX : 0 < X.card
        · rw [badMultiset_plug G C R X hX, add_eq_zero] at hCX
          exact hCX.2
        · rw [badMultiset_eq_zero_iff]
          intro n P hn hP
          obtain ⟨f⟩ := hP.nonempty_embedding
          have hX0 : X.card = 0 := Nat.eq_zero_of_not_pos hX
          have hle := Fintype.card_le_of_injective f f.injective
          rw [Fintype.card_fin, Fintype.card_fin] at hle
          change n ≤ X.card at hle
          omega)
      hH' hH₂
    exact ⟨d1.comp d2, hd1, hd2⟩

/-! ### 3. Zero-Measure `lem:g` Chain in `{ss↑, p↓} ⊆ GS+` -/

/-- Convert any `OpenDeriv {ssur, pdr} H₁ H₂` into a `GSplusChain` of measure `0`. -/
public theorem gsplusChainOfSsurPdr_measure_zero (G : Graph) {H₁ H₂ : Graph}
    (d : Derivation {ssur, pdr} H₁ H₂) :
    ∃ c : GSplusChain H₁ H₂, c.measure G = 0 := by
  induction d with
  | id H => exact ⟨GSplusChain.refl H, GSplusChain.measure_refl G H⟩
  | iso e => exact ⟨GSplusChain.iso e, GSplusChain.measure_iso G e⟩
  | step r hr hab =>
    let eEmp (X : Graph) : GraphIso X (contextPlug unitGraph ∅ X) :=
      ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph X).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar X)).symm
    rcases hr with rfl | rfl
    · rcases ssur_iff.mp hab with ⟨B, S, A, hS, hA, rfl, rfl⟩
      exact ⟨.single (.ssurStep unitGraph ∅ B S A hS hA (eEmp _) (eEmp _)), by
        rw [GSplusChain.measure_single, GSplusStep.intro_ssurStep]⟩
    · rcases pdr_iff.mp hab with ⟨n, Q, M, N, hn, hQ, hM, rfl, rfl⟩
      exact ⟨.single (.pdrStep unitGraph ∅ Q M N hn hQ hM (eEmp _) (eEmp _)), by
        rw [GSplusChain.measure_single, GSplusStep.intro_pdrStep]⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁⟩ := ih₁
    obtain ⟨c₂, h₂⟩ := ih₂
    exact ⟨c₁.append c₂, by simp [h₁, h₂]⟩
  | compose Q _ ih =>
    choose c hc using ih
    exact ⟨GSplusChain.compose Q c, GSplusChain.measure_compose_eq_zero G Q c hc⟩

private theorem switch_par_tens_ssur_pdr (X₁ Y₁ X₂ Y₂ : Graph) :
    Derives {ssur, pdr} (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph (parGraph X₁ X₂) (tensGraph Y₁ Y₂)) := by
  have hsw : IsDerivable {ssur, pdr} swir :=
    lem_switch_of_ssur (RuleDerivable.of_mem (by simp))
  have d1 := hsw _ _ (swir_iff.mpr ⟨X₁, Y₁, parGraph X₂ Y₂, rfl, rfl⟩)
  have d2 : Derives {ssur, pdr} (parGraph X₁ (tensGraph Y₁ (parGraph X₂ Y₂)))
      (parGraph X₁ (tensGraph (parGraph X₂ Y₂) Y₁)) :=
    OpenDerives.par (OpenDerives.refl _ _)
      (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)
  have d3 : Derives {ssur, pdr} (parGraph X₁ (tensGraph (parGraph X₂ Y₂) Y₁))
      (parGraph X₁ (parGraph X₂ (tensGraph Y₂ Y₁))) :=
    OpenDerives.par (OpenDerives.refl _ _) (hsw _ _ (swir_iff.mpr ⟨X₂, Y₂, Y₁, rfl, rfl⟩))
  have d4 : Derives {ssur, pdr} (parGraph X₁ (parGraph X₂ (tensGraph Y₂ Y₁)))
      (parGraph (parGraph X₁ X₂) (tensGraph Y₁ Y₂)) :=
    OpenDerives.of_iso
      (SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
          SimpleGraph.FinVertexLabeledGraph.Iso.tensComm))
  exact d1.trans (d2.trans (d3.trans d4))

private theorem switch_tens_par_ssur_pdr (X₁ Y₁ X₂ Y₂ : Graph) :
    Derives {ssur, pdr} (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph (tensGraph X₁ X₂) (parGraph Y₁ Y₂)) :=
  (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
      SimpleGraph.FinVertexLabeledGraph.Iso.parComm
      SimpleGraph.FinVertexLabeledGraph.Iso.parComm)).trans
    ((switch_par_tens_ssur_pdr Y₁ X₁ Y₂ X₂).trans
      (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm))

private theorem sigma_mk_cast' {α : Type*} {f : α → ℕ} {a b : α} (h : a = b) (x : Fin (f b)) :
    (⟨a, Fin.cast (by rw [h]) x⟩ : (i : α) × Fin (f i)) = ⟨b, x⟩ := by
  subst h; rfl

private noncomputable def composeSubstIso' {n k : ℕ} {Q : SimpleGraph (Fin n)}
    {P : SimpleGraph (Fin k)} {m : Fin k → ℕ} {H : ∀ j : Fin k, SimpleGraph (Fin (m j))}
    (e : Q ≃g P.subst H) (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (skeletonCompose P (fun j ↦ skeletonCompose (H j) (fun u ↦ F (e.symm ⟨j, u⟩)))) := by
  let G_inner (j : Fin k) : Graph := skeletonCompose (H j) (fun u ↦ F (e.symm ⟨j, u⟩))
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso P G_inner
  let eIn (j : Fin k) := SimpleGraph.FinVertexLabeledGraph.composeIso (H j)
    (fun u ↦ F (e.symm ⟨j, u⟩))
  let g : ((j : Fin k) × Fin (G_inner j).card) → ((i : Fin n) × Fin (F i).card) :=
    fun ⟨j, y⟩ ↦ ⟨e.symm ⟨j, (eIn j y).1⟩, (eIn j y).2⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ h
      rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
      rcases Sigma.mk.inj_iff.mp (e.symm.injective h1) with ⟨rfl, hu⟩
      exact Sigma.ext rfl (heq_of_eq ((eIn j₁).injective (Sigma.ext (eq_of_heq hu) h2)))
    · rintro ⟨i, x⟩
      have hiu : e.symm ⟨(e i).1, (e i).2⟩ = i := e.symm_apply_apply i
      let y : Fin (G_inner (e i).1).card := (eIn (e i).1).symm ⟨(e i).2, Fin.cast (by rw [hiu]) x⟩
      refine ⟨⟨(e i).1, y⟩, ?_⟩
      change (⟨e.symm ⟨(e i).1, (eIn (e i).1 y).1⟩, (eIn (e i).1 y).2⟩ :
        (i : Fin n) × Fin (F i).card) = ⟨i, x⟩
      rw [(eIn (e i).1).apply_symm_apply]
      exact sigma_mk_cast' (f := fun i ↦ (F i).card) hiu x
  let eMid : (SimpleGraph.LabeledGraph.compose P (fun j ↦ (G_inner j).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.ofBijective g hg)
      (fun {x y} ↦ by
        rcases x with ⟨j₁, y₁⟩; rcases y with ⟨j₂, y₂⟩
        let p₁ := eIn j₁ y₁; let p₂ := eIn j₂ y₂
        change (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).graph.Adj
          ⟨e.symm ⟨j₁, p₁.1⟩, p₁.2⟩ ⟨e.symm ⟨j₂, p₂.1⟩, p₂.2⟩ ↔ _
        rcases eq_or_ne j₁ j₂ with rfl | hjne
        · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]
          have hinner := (eIn j₁).map_adj_iff (u := y₁) (v := y₂)
          change (SimpleGraph.LabeledGraph.compose (H j₁)
            (fun u ↦ (F (e.symm ⟨j₁, u⟩)).toLabeledGraph)).graph.Adj p₁ p₂ ↔
            (G_inner j₁).graph.Adj y₁ y₂ at hinner
          rw [← hinner]
          rcases eq_or_ne p₁.1 p₂.1 with hp | hpne
          · rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
            dsimp only at hp ⊢; subst hp
            simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]
          · have hene : e.symm ⟨j₁, p₁.1⟩ ≠ e.symm ⟨j₁, p₂.1⟩ := fun h ↦
              hpne (eq_of_heq (Sigma.mk.inj_iff.mp (e.symm.injective h)).2)
            rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hene,
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hpne]
            have hadj := e.symm.map_adj_iff (v := (⟨j₁, p₁.1⟩ : (j : Fin k) × Fin (m j)))
              (w := ⟨j₁, p₂.1⟩)
            rw [hadj, SimpleGraph.subst_adj_mk_same]
        · have hene : e.symm ⟨j₁, p₁.1⟩ ≠ e.symm ⟨j₂, p₂.1⟩ :=
            fun h ↦ hjne (congrArg Sigma.fst (e.symm.injective h))
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hene,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hjne]
          have hadj := e.symm.map_adj_iff (v := (⟨j₁, p₁.1⟩ : (j : Fin k) × Fin (m j)))
            (w := ⟨j₂, p₂.1⟩)
          rw [hadj, SimpleGraph.subst_adj_mk_of_ne hjne])
      (fun ⟨j, y⟩ ↦ by
        change (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).label
          ⟨e.symm ⟨j, (eIn j y).1⟩, (eIn j y).2⟩ = (G_inner j).label y
        simp only [SimpleGraph.LabeledGraph.compose_label_mk]
        exact (eIn j).map_label y)
  exact e1.trans (eMid.symm.trans e2.symm)

private noncomputable def composeSumIso' {n a b : ℕ} {Q : SimpleGraph (Fin n)}
    {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)} (e : Q ≃g (A ⊕g B)) (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (parGraph (skeletonCompose A (fun u ↦ F (e.symm (.inl u))))
        (skeletonCompose B (fun v ↦ F (e.symm (.inr v))))) := by
  let H : ∀ j : Fin 2, SimpleGraph (Fin (![a, b] j)) := fun | ⟨0, _⟩ => A | ⟨1, _⟩ => B
  let eSum : (A ⊕g B) ≃g ((⊥ : SimpleGraph (Fin 2)).subst H) :=
    { toFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
      invFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨j, u⟩ ↦ by fin_cases j <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | u <;> rcases y with v | v
        · erw [SimpleGraph.subst_adj_mk_same]; rfl
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (0 : Fin 2) ≠ 1)]; simp
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (1 : Fin 2) ≠ 0)]; simp
        · erw [SimpleGraph.subst_adj_mk_same]; rfl }
  exact (composeSubstIso' (e.trans eSum) F).trans
    (SimpleGraph.FinVertexLabeledGraph.composeBotTwoIso _)

private noncomputable def composeJoinIso' {n a b : ℕ} {Q : SimpleGraph (Fin n)}
    {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)} (e : Q ≃g (A.join B))
    (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (tensGraph (skeletonCompose A (fun u ↦ F (e.symm (.inl u))))
        (skeletonCompose B (fun v ↦ F (e.symm (.inr v))))) := by
  let H : ∀ j : Fin 2, SimpleGraph (Fin (![a, b] j)) := fun | ⟨0, _⟩ => A | ⟨1, _⟩ => B
  let eJoin : (A.join B) ≃g ((⊤ : SimpleGraph (Fin 2)).subst H) :=
    { toFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
      invFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨j, u⟩ ↦ by fin_cases j <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | u <;> rcases y with v | v
        · erw [SimpleGraph.subst_adj_mk_same]; simp [SimpleGraph.join_adj_inl]; rfl
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          simp [SimpleGraph.join_adj_inl_inr]
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          simp [SimpleGraph.join_adj_inr_inl]
        · erw [SimpleGraph.subst_adj_mk_same]; simp [SimpleGraph.join_adj_inr]; rfl }
  exact (composeSubstIso' (e.trans eJoin) F).trans
    (SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso _)

private noncomputable def composeRemoveEmptyIso' {m : ℕ} (Q : SimpleGraph (Fin (m + 1)))
    (F : Fin (m + 1) → Graph) (i : Fin (m + 1)) (hFi : (F i).card = 0) :
    GraphIso (skeletonCompose Q F)
      (skeletonCompose (Q.comap i.succAbove) (fun k ↦ F (i.succAbove k))) := by
  let Q' := Q.comap i.succAbove
  let F' := fun k ↦ F (i.succAbove k)
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso Q' F'
  let g : ((k : Fin m) × Fin (F' k).card) → ((j : Fin (m + 1)) × Fin (F j).card) :=
    fun ⟨k, u⟩ ↦ ⟨i.succAbove k, u⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h
      rcases Sigma.mk.inj_iff.mp h with ⟨hk, hu⟩
      have hkeq : k₁ = k₂ := Fin.succAbove_right_injective hk
      subst hkeq; exact Sigma.ext rfl hu
    · rintro ⟨j, u⟩
      by_cases hj : j = i
      · subst hj; exact Fin.elim0 (Fin.cast hFi u)
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨⟨k, u⟩, rfl⟩
  let eMid : (SimpleGraph.LabeledGraph.compose Q' (fun k ↦ (F' k).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose Q (fun j ↦ (F j).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.ofBijective g hg)
      (fun {x y} ↦ by
        rcases x with ⟨k₁, u₁⟩; rcases y with ⟨k₂, u₂⟩
        change (SimpleGraph.LabeledGraph.compose Q (fun j ↦ (F j).toLabeledGraph)).graph.Adj
          ⟨i.succAbove k₁, u₁⟩ ⟨i.succAbove k₂, u₂⟩ ↔ _
        rcases eq_or_ne k₁ k₂ with rfl | hne
        · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]; rfl
        · have hne' : i.succAbove k₁ ≠ i.succAbove k₂ := Fin.succAbove_right_injective.ne hne
          simp only [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne',
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne, Q', SimpleGraph.comap_adj])
      (fun ⟨k, u⟩ ↦ by
        change (SimpleGraph.LabeledGraph.compose Q (fun j ↦ (F j).toLabeledGraph)).label
          ⟨i.succAbove k, u⟩ = _
        simp only [SimpleGraph.LabeledGraph.compose_label_mk]; rfl)
  exact e1.trans (eMid.symm.trans e2.symm)

private theorem lem_g_down_ssur_pdr {n : ℕ} (Q : SimpleGraph (Fin n)) (M N : Fin n → Graph)
    (hMN : ∀ i, (M i).card = 0 → (N i).card = 0) :
    Derives {ssur, pdr} (bigTensGraph fun i ↦ parGraph (M i) (N i))
      (parGraph (skeletonCompose Q M) (skeletonCompose Qᶜ N)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · exact OpenDerives.of_iso
        ((LinearLogic.graphBigTensZeroIso _).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty unitGraph).symm.trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.composeZeroIso Q M).symm
              (SimpleGraph.FinVertexLabeledGraph.composeZeroIso Qᶜ N).symm)))
    · by_cases hm0 : m = 0
      · subst hm0
        exact OpenDerives.of_iso
          ((LinearLogic.graphBigTensOneIso _).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.composeOneIso Q M).symm
              (SimpleGraph.FinVertexLabeledGraph.composeOneIso Qᶜ N).symm))
      · by_cases hex : ∃ i : Fin (m + 1), (M i).card = 0
        · rcases hex with ⟨i, hMi⟩
          have hNi : (N i).card = 0 := hMN i hMi
          have hMNi : (parGraph (M i) (N i)).card = 0 := by
            change (SimpleGraph.FinVertexLabeledGraph.par (M i) (N i)).card = 0
            rw [SimpleGraph.FinVertexLabeledGraph.par_card]
            exact Nat.add_eq_zero_iff.mpr ⟨hMi, hNi⟩
          let Q' : SimpleGraph (Fin m) := Q.comap i.succAbove
          let M' : Fin m → Graph := fun k ↦ M (i.succAbove k)
          let N' : Fin m → Graph := fun k ↦ N (i.succAbove k)
          have htop : ((⊤ : SimpleGraph (Fin (m + 1))).comap i.succAbove) = ⊤ := by
            ext u v; simp [SimpleGraph.comap_adj, Fin.succAbove_right_injective.ne_iff]
          have hQc : Q'ᶜ = Qᶜ.comap i.succAbove := by
            ext u v; simp [Q', SimpleGraph.compl_adj, SimpleGraph.comap_adj,
              Fin.succAbove_right_injective.ne_iff]
          have ePrem : GraphIso (bigTensGraph fun j ↦ parGraph (M j) (N j))
              (bigTensGraph fun k ↦ parGraph (M' k) (N' k)) :=
            (composeRemoveEmptyIso' (⊤ : SimpleGraph (Fin (m + 1)))
              (fun j ↦ parGraph (M j) (N j)) i hMNi).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [htop]; rfl))
          have eCM := (composeRemoveEmptyIso' Q M i hMi).symm
          have eCN : GraphIso (skeletonCompose Q'ᶜ N') (skeletonCompose Qᶜ N) :=
            (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hQc])).trans
              (composeRemoveEmptyIso' Qᶜ N i hNi).symm
          exact (OpenDerives.of_iso ePrem).trans
            ((ih m (Nat.lt_succ_self m) Q' M' N' (fun k hk ↦ hMN (i.succAbove k) hk)).trans
              (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eCM eCN)))
        · push Not at hex
          have hMpos : ∀ i : Fin (m + 1), 0 < (M i).card := fun i ↦ Nat.pos_of_ne_zero (hex i)
          let GQ : Graph := ⟨m + 1, ⟨Q, fun _ ↦ litA⟩⟩
          rcases lem_newhope_exists GQ (Nat.succ_pos m) with h1 | h2 | h3 | h4
          · rw [gallaiCase1_iff] at h1; exact absurd (Nat.succ.inj h1) hm0
          · rcases (gallaiCase2_iff GQ).mp h2 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
            let e : Q ≃g (A.graph ⊕g B.graph) :=
              eAB.toSimpleGraphIso.trans
                (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso
            let eTop : (⊤ : SimpleGraph (Fin (m + 1))) ≃g
                ((⊤ : SimpleGraph (Fin A.card)).join (⊤ : SimpleGraph (Fin B.card))) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  change _ ↔ x ≠ y; rw [← e.injective.ne_iff]
                  rcases e x with u | u <;> rcases e y with v | v <;>
                    simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
                      SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl] }
            let eCompl : Qᶜ ≃g (A.graphᶜ.join B.graphᶜ) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  have hc := SimpleGraph.compl_sum_eq_join_compl A.graph B.graph
                  simpa [hc] using (SimpleGraph.Iso.compl e).map_rel_iff (a := x) (b := y) }
            exact (OpenDerives.of_iso (composeJoinIso' eTop _)).trans
              ((OpenDerives.tens
                (ih A.card hAlt A.graph _ _ (fun u hu ↦ hMN _ hu))
                (ih B.card hBlt B.graph _ _ (fun v hv ↦ hMN _ hv))).trans
                ((switch_par_tens_ssur_pdr _ _ _ _).trans
                  (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                    (composeSumIso' e M).symm (composeJoinIso' eCompl N).symm))))
          · rcases (gallaiCase3_iff GQ).mp h3 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
            let e : Q ≃g (A.graph.join B.graph) :=
              eAB.toSimpleGraphIso.trans
                (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso
            let eTop : (⊤ : SimpleGraph (Fin (m + 1))) ≃g
                ((⊤ : SimpleGraph (Fin A.card)).join (⊤ : SimpleGraph (Fin B.card))) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  change _ ↔ x ≠ y; rw [← e.injective.ne_iff]
                  rcases e x with u | u <;> rcases e y with v | v <;>
                    simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
                      SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl] }
            let eCompl : Qᶜ ≃g (A.graphᶜ ⊕g B.graphᶜ) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  have hc := SimpleGraph.compl_join_eq_sum_compl A.graph B.graph
                  simpa [hc] using (SimpleGraph.Iso.compl e).map_rel_iff (a := x) (b := y) }
            exact (OpenDerives.of_iso (composeJoinIso' eTop _)).trans
              ((OpenDerives.tens
                (ih A.card hAlt A.graph _ _ (fun u hu ↦ hMN _ hu))
                (ih B.card hBlt B.graph _ _ (fun v hv ↦ hMN _ hv))).trans
                ((switch_tens_par_ssur_pdr _ _ _ _).trans
                  (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                    (composeJoinIso' e M).symm (composeSumIso' eCompl N).symm))))
          · rcases (gallaiCase4_iff GQ).mp h4 with ⟨k, P, H, hk, hP, hH, ⟨ePH⟩⟩
            let e : Q ≃g (P.subst (fun j ↦ (H j).graph)) :=
              ePH.toSimpleGraphIso.trans
                (SimpleGraph.FinVertexLabeledGraph.composeIso P H).toSimpleGraphIso
            let eTop : (⊤ : SimpleGraph (Fin (m + 1))) ≃g
                ((⊤ : SimpleGraph (Fin k)).subst (fun j ↦ (⊤ : SimpleGraph (Fin (H j).card)))) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  change ((⊤ : SimpleGraph (Fin k)).subst
                    (fun j ↦ (⊤ : SimpleGraph (Fin (H j).card)))).Adj (e x) (e y) ↔ x ≠ y
                  rw [← e.injective.ne_iff]
                  rcases e x with ⟨j₁, u₁⟩; rcases e y with ⟨j₂, u₂⟩
                  rcases eq_or_ne j₁ j₂ with rfl | hj
                  · simp [SimpleGraph.subst_adj_mk_same]
                  · simp [SimpleGraph.subst_adj_mk_of_ne hj, hj] }
            let eCompl : Qᶜ ≃g (Pᶜ.subst (fun j ↦ (H j).graphᶜ)) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  have hc := SimpleGraph.compl_subst P (fun j ↦ (H j).graph)
                  simpa [hc] using (SimpleGraph.Iso.compl e).map_rel_iff (a := x) (b := y) }
            let Mj (j : Fin k) := fun u ↦ M (e.symm ⟨j, u⟩)
            let Nj (j : Fin k) := fun u ↦ N (e.symm ⟨j, u⟩)
            let M' (j : Fin k) : Graph := skeletonCompose (H j).graph (Mj j)
            let N' (j : Fin k) : Graph := skeletonCompose (H j).graphᶜ (Nj j)
            have hM'pos : ∀ j : Fin k, 0 < (M' j).card := fun j ↦ by
              change 0 < (SimpleGraph.FinVertexLabeledGraph.compose (H j).graph (Mj j)).card
              rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
              have hle : (H j).card ≤ ∑ u : Fin (H j).card, (Mj j u).card := by
                have h1 : ∀ u ∈ (Finset.univ : Finset (Fin (H j).card)), 1 ≤ (Mj j u).card :=
                  fun u _ ↦ hMpos (e.symm ⟨j, u⟩)
                simpa using Finset.sum_le_sum h1
              exact lt_of_lt_of_le (hH j).1 hle
            have hpdr : pdr (bigTensGraph fun j ↦ parGraph (M' j) (N' j))
                (parGraph (skeletonCompose P M') (skeletonCompose Pᶜ N')) := by
              rw [pdr_iff]
              refine ⟨k, Pᶜ, M', N', hk, SimpleGraph.isPrimeGraph_compl.mpr hP, hM'pos, rfl, ?_⟩
              rw [compl_compl]
            exact (OpenDerives.of_iso (composeSubstIso' eTop _)).trans
              ((OpenDerives.compose (⊤ : SimpleGraph (Fin k))
                  (fun j ↦ ih (H j).card (hH j).2 (H j).graph (Mj j) (Nj j)
                    (fun u hu ↦ hMN _ hu))).trans
                ((OpenDerives.of_step (by simp) hpdr).trans
                  (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
                    (composeSubstIso' e M).symm (composeSubstIso' eCompl N).symm))))

/-- General composition down-rule `lem:g` is derivable in `{ss↑, p↓}` and therefore yields a
zero-measure `GSplusChain`. -/
public theorem lem_g_down_zeroMeasure (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    (M N : Fin n → Graph) (hMN : ∀ i, (M i).card = 0 → (N i).card = 0) :
    ∃ c : GSplusChain (bigTensGraph fun i ↦ parGraph (M i) (N i))
      (parGraph (skeletonCompose Q M) (skeletonCompose Qᶜ N)),
      c.measure G = 0 := by
  obtain ⟨d⟩ := lem_g_down_ssur_pdr Q M N hMN
  exact gsplusChainOfSsurPdr_measure_zero G d

/-! ### 4. Module Edge Deletion, `ss↓` Factorization, and Cases A/B Commutation -/

/-- Disconnecting a nonempty submodule `A ⊆ U` from `U \ A` inside a module `U` of `H` is a
0- or 1-step `ss↓` chain whose measure is at most `ssdrBadIntro G (H[U \ A])
  (moduleDecompS H U A)`. -/
public theorem moduleDelEdges_ssdrChain (G H : Graph) {U A : Set (Fin H.card)}
    (hAU : A ⊆ U) (hU : IsModule H U) (hA : IsModule H A) (hAne : A.Nonempty) :
    ∃ c : GSplusChain H (delEdgesBetween H A (U \ A)),
      c.measure G ≤ ssdrBadIntro G (H.induce (U \ A)) (moduleDecompS H U A) := by
  classical
  let C := H.induce Uᶜ; let B := H.induce (U \ A); let Ag := H.induce A
  let R := moduleDecompR H U; let S := moduleDecompS H U A
  by_cases hS : S.Nonempty
  · have hApos : 0 < Ag.card := by
      rcases hAne with ⟨a, ha⟩
      exact Fin.pos ((SimpleGraph.FinVertexLabeledGraph.induceIso H A).symm ⟨a, ha⟩)
    refine ⟨.single (.ssdrStep C R B S Ag hS hApos (moduleDecompIso hAU hU hA)
      (moduleDelEdgesIso hAU hU)), ?_⟩
    rw [GSplusChain.measure_single, GSplusStep.intro_ssdrStep]
  · have hno : ∀ a ∈ A, ∀ b ∈ U \ A, ¬ H.graph.Adj a b := by
      intro a ha b hb hadj
      let eB := SimpleGraph.FinVertexLabeledGraph.induceIso H (U \ A)
      refine hS ⟨eB.symm ⟨b, hb⟩, fun a' ha' ↦ ?_⟩
      change H.graph.Adj (eB (eB.symm ⟨b, hb⟩)).1 a'
      rw [eB.apply_symm_apply]
      exact (hA hb.2 ha ha').mp hadj.symm
    exact ⟨.iso (delEdgesBetween_eq_of_no_adj hno),
      by rw [GSplusChain.measure_iso]; exact Multiset.zero_le _⟩

/-- Prime-module factorization of an `ss↓` rule `B[A]_S ⊢ B ⅋ A`: lifts `pm0` on `B[•]_S`
with `pm0.fiber i₀ = {•}` to `pm` on `B[A]_S`, yielding `S_out ⊆ S` with `ssdrBadIntro G B S_out =
  0`. -/
private theorem ssdr_primeModule_factor {G B A : Graph} {S : Set (Fin B.card)} {M : ℕ}
    {P : SimpleGraph (Fin M)} (hA : 0 < A.card)
    (pm0 : PrimeModule (contextPlug B S (atomGraph litA)) M P) (i₀ : Fin M)
    (hfib : pm0.fiber i₀ = {plugSingleVertex B S}) :
    ∃ (pm : PrimeModule (contextPlug B S A) M P) (S_out : Set (Fin B.card)),
      Nonempty (GraphIso
        (delEdgesBetween (contextPlug B S A) (pm.fiber i₀) (pm.support \ pm.fiber i₀))
        (contextPlug B S_out A)) ∧
      ssdrBadIntro G B S_out = 0 := by
  classical
  let e1 := SimpleGraph.FinVertexLabeledGraph.plugIso B S (atomGraph litA)
  let eA := SimpleGraph.FinVertexLabeledGraph.plugIso B S A
  let z0 : Fin (atomGraph litA).card := ⟨0, by simp⟩
  have hv0 : e1 (plugSingleVertex B S) = .inr z0 := e1.apply_symm_apply _
  let fibB : Fin M → Set (Fin B.card) := fun k ↦ {b | e1.symm (.inl b) ∈ pm0.fiber k}
  have hfibB_eq : ∀ k, k ≠ i₀ → ∀ u ∈ pm0.fiber k, ∃ b ∈ fibB k, u = e1.symm (.inl b) := by
    intro k hk u hu
    cases h : e1 u with
    | inl b =>
      have hu' : u = e1.symm (.inl b) := e1.injective (h.trans (e1.apply_symm_apply _).symm)
      exact ⟨b, by change e1.symm (.inl b) ∈ pm0.fiber k; rwa [← hu'], hu'⟩
    | inr z =>
      have hz : z = z0 := Fin.ext (by have := z.isLt; simp [z0] at this ⊢; omega)
      have hu' : u = plugSingleVertex B S := e1.injective (h.trans (by rw [hz, hv0]))
      exact False.elim ((pm0.disjoint k i₀ hk).le_bot ⟨hu, by rw [hfib, hu']; rfl⟩)
  let fibX : Fin M → Set (Fin (contextPlug B S A).card) := fun k ↦
    if k = i₀ then {v | ∃ a, eA v = .inr a} else {v | ∃ b ∈ fibB k, eA v = .inl b}
  have hpm_ne : ∀ k, (fibX k).Nonempty := fun k ↦ by
    by_cases hk : k = i₀
    · simp only [fibX, hk, ↓reduceIte]
      exact ⟨eA.symm (.inr ⟨0, hA⟩), ⟨0, hA⟩, eA.apply_symm_apply _⟩
    · simp only [fibX, hk, ↓reduceIte]
      obtain ⟨u, hu⟩ := pm0.nonempty k
      obtain ⟨b, hb, _⟩ := hfibB_eq k hk u hu
      exact ⟨eA.symm (.inl b), b, hb, eA.apply_symm_apply _⟩
  have hpm_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (fibX k₁) (fibX k₂) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro v hv₁ hv₂
    by_cases h1 : k₁ = i₀
    · subst h1; simp only [fibX, ↓reduceIte, hne.symm] at hv₁ hv₂
      rcases hv₁ with ⟨a, ha⟩; rcases hv₂ with ⟨b, _, hb⟩; rw [ha] at hb; cases hb
    · by_cases h2 : k₂ = i₀
      · subst h2; simp only [fibX, ↓reduceIte, h1] at hv₁ hv₂
        rcases hv₁ with ⟨b, _, hb⟩; rcases hv₂ with ⟨a, ha⟩; rw [ha] at hb; cases hb
      · simp only [fibX, h1, h2, ↓reduceIte] at hv₁ hv₂
        rcases hv₁ with ⟨b₁, hb₁, he1⟩; rcases hv₂ with ⟨b₂, hb₂, he2⟩
        rw [he1] at he2; cases Sum.inl.inj he2
        exact (pm0.disjoint k₁ k₂ hne).le_bot ⟨hb₁, hb₂⟩
  have hpm_cross : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ u ∈ fibX k₁, ∀ v ∈ fibX k₂,
      (contextPlug B S A).graph.Adj u v ↔ P.Adj k₁ k₂ := by
    intro k₁ k₂ hne u hu v hv; rw [← eA.map_adj_iff]
    by_cases h1 : k₁ = i₀
    · subst h1; simp only [fibX, ↓reduceIte, hne.symm] at hu hv
      rcases hu with ⟨a, ha⟩; rcases hv with ⟨b, hb, hbv⟩
      rw [ha, hbv, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
      have h10 := pm0.cross_adj k₁ k₂ hne (plugSingleVertex B S) (by rw [hfib]; rfl)
        (e1.symm (.inl b)) hb
      rwa [← e1.map_adj_iff, hv0, e1.apply_symm_apply,
        SimpleGraph.LabeledGraph.plug_adj_inr_inl] at h10
    · by_cases h2 : k₂ = i₀
      · subst h2; simp only [fibX, ↓reduceIte, h1] at hu hv
        rcases hu with ⟨b, hb, hbu⟩; rcases hv with ⟨a, ha⟩
        rw [hbu, ha, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        have h10 := pm0.cross_adj k₁ k₂ hne (e1.symm (.inl b)) hb
          (plugSingleVertex B S) (by rw [hfib]; rfl)
        rwa [← e1.map_adj_iff, e1.apply_symm_apply, hv0,
          SimpleGraph.LabeledGraph.plug_adj_inl_inr] at h10
      · simp only [fibX, h1, h2, ↓reduceIte] at hu hv
        rcases hu with ⟨b₁, hb₁, hbu⟩; rcases hv with ⟨b₂, hb₂, hbv⟩
        rw [hbu, hbv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        have h10 := pm0.cross_adj k₁ k₂ hne (e1.symm (.inl b₁)) hb₁ (e1.symm (.inl b₂)) hb₂
        rwa [← e1.map_adj_iff, e1.apply_symm_apply, e1.apply_symm_apply,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl] at h10
  have hpm_mod : IsModule (contextPlug B S A) (⋃ k, fibX k) := by
    intro z hz u v hu hv
    have hzB : ∃ b, eA z = .inl b ∧ e1.symm (.inl b) ∉ pm0.support := by
      cases h : eA z with
      | inr a =>
        exact False.elim (hz (Set.mem_iUnion.mpr ⟨i₀, by simp only [fibX, ↓reduceIte]; exact ⟨a,
          h⟩⟩))
      | inl b =>
        refine ⟨b, rfl, fun hmem ↦ hz ?_⟩
        rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
        have hki : k ≠ i₀ := fun heq ↦ by
          subst heq; rw [hfib] at hk
          have := congrArg e1 (Set.mem_singleton_iff.mp hk)
          rw [e1.apply_symm_apply, hv0] at this; cases this
        exact Set.mem_iUnion.mpr ⟨k, by simp only [fibX, hki, ↓reduceIte]; exact ⟨b, hk, h⟩⟩
    rcases hzB with ⟨bz, hzb, hzb_out⟩
    have hmap : ∀ w ∈ ⋃ k, fibX k,
        (contextPlug B S A).graph.Adj z w ↔
          (contextPlug B S (atomGraph litA)).graph.Adj
            (e1.symm (.inl bz)) (plugSingleVertex B S) := by
      intro w hw; rcases Set.mem_iUnion.mp hw with ⟨k, hk⟩; rw [← eA.map_adj_iff, hzb]
      by_cases hki : k = i₀
      · subst hki; simp only [fibX, ↓reduceIte] at hk; rcases hk with ⟨a, ha⟩
        rw [ha, SimpleGraph.LabeledGraph.plug_adj_inl_inr, ← e1.map_adj_iff,
          e1.apply_symm_apply, hv0, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
      · simp only [fibX, hki, ↓reduceIte] at hk; rcases hk with ⟨bw, hbw, hbw_eq⟩
        rw [hbw_eq, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        have hm := pm0.isModule hzb_out (Set.mem_iUnion.mpr ⟨k, hbw⟩)
          (Set.mem_iUnion.mpr ⟨i₀, by rw [hfib]; rfl⟩)
        rwa [← e1.map_adj_iff, e1.apply_symm_apply, e1.apply_symm_apply,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
    rw [hmap u hu, hmap v hv]
  let pm : PrimeModule (contextPlug B S A) M P :=
    ⟨pm0.hn, pm0.hP, fibX, hpm_ne, hpm_disj, hpm_cross, hpm_mod⟩
  let U_B : Set (Fin B.card) := ⋃ (k : Fin M) (_ : k ≠ i₀), fibB k
  let S_out : Set (Fin B.card) := S \ U_B
  refine ⟨pm, S_out, ?_, ?_⟩
  · let eOut := SimpleGraph.FinVertexLabeledGraph.plugIso B S_out A
    refine ⟨SimpleGraph.LabeledGraph.Iso.ofEquiv (eA.toEquiv.trans eOut.toEquiv.symm) ?_ ?_⟩
    · intro u₀ v₀
      suffices ∀ u v : Fin (contextPlug B S A).card,
          (contextPlug B S_out A).graph.Adj (eOut.symm (eA u)) (eOut.symm (eA v)) ↔
          ((contextPlug B S A).graph.Adj u v ∧
            ¬ ((u ∈ pm.fiber i₀ ∧ v ∈ pm.support \ pm.fiber i₀) ∨
              (u ∈ pm.support \ pm.fiber i₀ ∧ v ∈ pm.fiber i₀))) from this u₀ v₀
      intro u v
      rw [← eOut.map_adj_iff, eOut.apply_symm_apply, eOut.apply_symm_apply, ← eA.map_adj_iff]
      have hfib_iff : ∀ w, w ∈ pm.fiber i₀ ↔ ∃ a, eA w = .inr a := fun w ↦ by
        simp only [pm, fibX, ↓reduceIte, Set.mem_ofPred_eq]
      have hrest_iff : ∀ w, w ∈ pm.support \ pm.fiber i₀ ↔ ∃ b ∈ U_B, eA w = .inl b := fun w ↦ by
        refine ⟨fun ⟨hw, hwn⟩ ↦ ?_, fun ⟨b, hb, hbw⟩ ↦ ?_⟩
        · rcases Set.mem_iUnion.mp hw with ⟨k, hk⟩
          have hki : k ≠ i₀ := fun h ↦ hwn (h ▸ hk)
          simp only [pm, fibX, hki, ↓reduceIte] at hk; rcases hk with ⟨b, hb, hbw⟩
          exact ⟨b, Set.mem_iUnion₂.mpr ⟨k, hki, hb⟩, hbw⟩
        · rcases Set.mem_iUnion₂.mp hb with ⟨k, hki, hbk⟩
          refine ⟨Set.mem_iUnion.mpr ⟨k, by simp only [pm, fibX, hki, ↓reduceIte]; exact ⟨b, hbk,
            hbw⟩⟩, fun hwi ↦ by rcases (hfib_iff w).mp hwi with ⟨a, ha⟩; rw [ha] at hbw; cases hbw⟩
      have hnl : ∀ w b, eA w = .inl b → w ∉ pm.fiber i₀ := fun w b hw h ↦ by
        rcases (hfib_iff w).mp h with ⟨_, ha⟩; rw [hw] at ha; cases ha
      have hrl : ∀ w b, eA w = .inl b → (w ∈ pm.support \ pm.fiber i₀ ↔ b ∈ U_B) := fun w b hw ↦ by
        rw [hrest_iff w]
        exact ⟨fun ⟨b', hb', h⟩ ↦ by rw [hw] at h; cases Sum.inl.inj h; exact hb',
          fun hb ↦ ⟨b, hb, hw⟩⟩
      cases hu : eA u with
      | inl bu =>
        have hun := hnl u bu hu
        cases hv : eA v with
        | inl bv =>
          have hvn := hnl v bv hv
          rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          tauto
        | inr av =>
          have hvi : v ∈ pm.fiber i₀ := (hfib_iff v).mpr ⟨av, hv⟩
          have hur := hrl u bu hu
          rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          change (bu ∈ S ∧ bu ∉ U_B) ↔ _; tauto
      | inr au =>
        have hui : u ∈ pm.fiber i₀ := (hfib_iff u).mpr ⟨au, hu⟩
        cases hv : eA v with
        | inl bv =>
          have hvn := hnl v bv hv; have hvr := hrl v bv hv
          rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          change (bv ∈ S ∧ bv ∉ U_B) ↔ _; tauto
        | inr av =>
          have hur : u ∉ pm.support \ pm.fiber i₀ := fun h ↦ h.2 hui
          have hvr : v ∉ pm.support \ pm.fiber i₀ := fun h ↦ h.2 ((hfib_iff v).mpr ⟨av, hv⟩)
          rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
          tauto
    · intro u₀
      suffices ∀ u : Fin (contextPlug B S A).card,
          (contextPlug B S_out A).toLabeledGraph.label (eOut.symm (eA u)) =
          (contextPlug B S A).toLabeledGraph.label u from this u₀
      intro u; rw [← eOut.map_label, eOut.apply_symm_apply, ← eA.map_label]; cases eA u <;> rfl
  · have hUB_out : ∀ b, b ∉ U_B → e1.symm (.inl b) ∉ pm0.support := fun b hb hmem ↦ hb (by
      rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
      have hki : k ≠ i₀ := fun h ↦ by
        subst h; rw [hfib] at hk
        have := congrArg e1 (Set.mem_singleton_iff.mp hk)
        rw [e1.apply_symm_apply, hv0] at this; cases this
      exact Set.mem_iUnion₂.mpr ⟨k, hki, hk⟩)
    have hUB_mod : IsModule B U_B := by
      intro z hz u v hu hv
      rcases Set.mem_iUnion₂.mp hu with ⟨ku, _, hku⟩; rcases Set.mem_iUnion₂.mp hv with ⟨kv, _, hkv⟩
      have hm := pm0.isModule (hUB_out z hz) (Set.mem_iUnion.mpr ⟨ku, hku⟩)
        (Set.mem_iUnion.mpr ⟨kv, hkv⟩)
      rwa [← e1.map_adj_iff, ← e1.map_adj_iff, e1.apply_symm_apply, e1.apply_symm_apply,
        e1.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inl,
        SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
    have hUB_ne : U_B.Nonempty := by
      let k₁ : Fin M := if i₀.1 = 0 then ⟨1, by have := pm0.hn; omega⟩
        else ⟨0, by have := pm0.hn; omega⟩
      have hk₁ : k₁ ≠ i₀ := by by_cases h0 : i₀.1 = 0 <;> simp [k₁, h0, Fin.ext_iff]; omega
      obtain ⟨u, hu⟩ := pm0.nonempty k₁; obtain ⟨b, hb, _⟩ := hfibB_eq k₁ hk₁ u hu
      exact ⟨b, Set.mem_iUnion₂.mpr ⟨k₁, hk₁, hb⟩⟩
    have hSout_iff : ∀ b, b ∉ U_B → (b ∈ S_out ↔ ∀ u ∈ U_B, B.graph.Adj b u) := by
      intro b hb; simp only [S_out, Set.mem_sdiff, hb, not_false_eq_true, and_true]
      obtain ⟨u₀, hu₀⟩ := hUB_ne; constructor
      · intro hbS u hu; rcases Set.mem_iUnion₂.mp hu with ⟨k, _, hk⟩
        have hm := pm0.isModule (hUB_out b hb) (Set.mem_iUnion.mpr ⟨i₀, by rw [hfib]; rfl⟩)
          (Set.mem_iUnion.mpr ⟨k, hk⟩)
        rw [← e1.map_adj_iff, ← e1.map_adj_iff, e1.apply_symm_apply, hv0, e1.apply_symm_apply,
          SimpleGraph.LabeledGraph.plug_adj_inl_inr,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
        exact hm.mp hbS
      · intro hall; rcases Set.mem_iUnion₂.mp hu₀ with ⟨k, _, hk⟩
        have hm := pm0.isModule (hUB_out b hb) (Set.mem_iUnion.mpr ⟨k, hk⟩)
          (Set.mem_iUnion.mpr ⟨i₀, by rw [hfib]; rfl⟩)
        rw [← e1.map_adj_iff, ← e1.map_adj_iff, e1.apply_symm_apply, hv0, e1.apply_symm_apply,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl,
          SimpleGraph.LabeledGraph.plug_adj_inl_inr] at hm
        exact hm.mp (hall u₀ hu₀)
    let C_out := B.induce U_Bᶜ; let R_out := moduleDecompR B U_B; let G_UB := B.induce U_B
    have hUB_pos : 0 < G_UB.card := by
      obtain ⟨b, hb⟩ := hUB_ne
      exact Fin.pos ((SimpleGraph.FinVertexLabeledGraph.induceIso B U_B).symm ⟨b, hb⟩)
    have hB_iso : GraphEquiv B (contextPlug C_out R_out G_UB) := ⟨induceModulePlugIso hUB_mod⟩
    let eBOut := SimpleGraph.FinVertexLabeledGraph.plugIso B S_out (atomGraph litA)
    let eCOut := SimpleGraph.FinVertexLabeledGraph.plugIso C_out R_out
      (parGraph G_UB (atomGraph litA))
    let ePar := SimpleGraph.FinVertexLabeledGraph.parIso G_UB (atomGraph litA)
    let eC := SimpleGraph.FinVertexLabeledGraph.induceIso B U_Bᶜ
    let eG := SimpleGraph.FinVertexLabeledGraph.induceIso B U_B
    let mid : Fin B.card ⊕ Fin (atomGraph litA).card ≃
        Fin C_out.card ⊕ (Fin G_UB.card ⊕ Fin (atomGraph litA).card) :=
      { toFun := fun s ↦ match s with
          | .inl b =>
            if hb : b ∈ U_B then .inr (.inl (eG.symm ⟨b, hb⟩)) else .inl (eC.symm ⟨b, hb⟩)
          | .inr a => .inr (.inr a)
        invFun := fun t ↦ match t with
          | .inl c => .inl (eC c).1 | .inr (.inl g) => .inl (eG g).1 | .inr (.inr a) => .inr a
        left_inv := fun s ↦ by
          rcases s with b | a
          · by_cases hb : b ∈ U_B
            · simp only [hb, ↓reduceDIte, eG.apply_symm_apply]
            · simp only [hb, ↓reduceDIte, eC.apply_symm_apply]
          · rfl
        right_inv := fun t ↦ by
          rcases t with c | g | a
          · have hc : (eC c).1 ∉ U_B := (eC c).2
            simp only [hc, ↓reduceDIte, Subtype.coe_eta, eC.symm_apply_apply]
          · have hg : (eG g).1 ∈ U_B := (eG g).2
            simp only [hg, ↓reduceDIte, Subtype.coe_eta, eG.symm_apply_apply]
          · rfl }
    let eqv := eBOut.toEquiv.trans
      (mid.trans ((Equiv.sumCongr (Equiv.refl _) ePar.toEquiv.symm).trans eCOut.toEquiv.symm))
    have hmap : ∀ x, eBOut (eqv.symm x) = match eCOut x with
        | .inl c => .inl (eC c).1
        | .inr z => match ePar z with | .inl g => .inl (eG g).1 | .inr a => .inr a := fun x ↦ by
      change eBOut (eBOut.symm (mid.symm (Sum.map id ePar (eCOut x)))) = _
      rw [eBOut.apply_symm_apply]
      cases h1 : eCOut x with
      | inl c => rfl
      | inr z => rw [Sum.map_inr]; cases h2 : ePar z <;> (dsimp only; rw [h2]; rfl)
    let eBS_iso : (contextPlug B S_out (atomGraph litA)).graph ≃g
        (contextPlug C_out R_out (parGraph G_UB (atomGraph litA))).graph :=
      SimpleGraph.Iso.symm
        { toEquiv := eqv.symm
          map_rel_iff' := fun {x y} ↦ by
            change (contextPlug B S_out (atomGraph litA)).graph.Adj (eqv.symm x) (eqv.symm y) ↔
              (contextPlug C_out R_out (parGraph G_UB (atomGraph litA))).graph.Adj x y
            rw [← eBOut.map_adj_iff, hmap x, hmap y, ← eCOut.map_adj_iff]
            cases hx : eCOut x with
            | inl c₁ =>
              cases hy : eCOut y with
              | inl c₂ =>
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                exact (eC.map_adj_iff (u := c₁) (v := c₂)).symm
              | inr z₂ =>
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                cases hz₂ : ePar z₂ with
                | inl g₂ =>
                  dsimp only; rw [hz₂, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                  exact ⟨fun h u hu ↦ (hUB_mod (eC c₁).2 (eG g₂).2 hu).mp h,
                    fun h ↦ h _ (eG g₂).2⟩
                | inr a₂ =>
                  dsimp only; rw [hz₂, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                  exact hSout_iff (eC c₁).1 (eC c₁).2
            | inr z₁ =>
              cases hy : eCOut y with
              | inl c₂ =>
                rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                cases hz₁ : ePar z₁ with
                | inl g₁ =>
                  dsimp only; rw [hz₁, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                  exact ⟨fun h u hu ↦ (hUB_mod (eC c₂).2 (eG g₁).2 hu).mp h.symm,
                    fun h ↦ (h _ (eG g₁).2).symm⟩
                | inr a₁ =>
                  dsimp only; rw [hz₁, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                  exact hSout_iff (eC c₂).1 (eC c₂).2
              | inr z₂ =>
                rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, ← ePar.map_adj_iff]
                cases hz₁ : ePar z₁ <;> cases hz₂ : ePar z₂ <;> dsimp only <;> rw [hz₁, hz₂]
                · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                    SimpleGraph.LabeledGraph.par_adj_inl]
                  exact (eG.map_adj_iff (u := _) (v := _)).symm
                · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                  exact iff_of_false (fun h ↦ h.2 (eG _).2)
                    (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
                · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                  exact iff_of_false (fun h ↦ h.2 (eG _).2)
                    (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
                · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                    SimpleGraph.LabeledGraph.par_adj_inr] }
    have hAtom0 : badMultiset G (atomGraph litA) = 0 := by
      rw [badMultiset_eq_zero_iff]; intro r R hr hR
      obtain ⟨f⟩ := hR.nonempty_embedding
      have hle := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle; change r ≤ 1 at hle; omega
    have hParPos : 0 < (parGraph G_UB (atomGraph litA)).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.par G_UB (atomGraph litA)).card
      rw [SimpleGraph.FinVertexLabeledGraph.par_card]; exact Nat.add_pos_left hUB_pos _
    rw [ssdrBadIntro_def, badMultiset_eq_of_simpleGraphIso G eBS_iso, badMultiset_iso G hB_iso,
      badMultiset_plug G C_out R_out _ hParPos, badMultiset_plug G C_out R_out G_UB hUB_pos,
      badMultiset_par, hAtom0, add_zero, tsub_self]

/-- Lift a prime module `pm` of `X` into `contextPlug C R X`. -/
@[expose] public noncomputable def primeModulePlugRight (C : Graph) (R : Set (Fin C.card))
    {X : Graph} {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule X M P) :
    PrimeModule (contextPlug C R X) M P where
  hn := pm.hn
  hP := pm.hP
  fiber := fun k ↦ (SimpleGraph.FinVertexLabeledGraph.plugIso C R X).symm '' (Sum.inr '' pm.fiber k)
  nonempty := fun k ↦ by obtain ⟨x, hx⟩ := pm.nonempty k; exact ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
  disjoint := fun i j hne ↦ by
    rw [Set.disjoint_left]
    rintro v ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, hEq⟩
    have hxy := Sum.inr.inj ((SimpleGraph.FinVertexLabeledGraph.plugIso C R X).symm.injective hEq)
    exact (pm.disjoint i j hne).le_bot ⟨hx, hxy ▸ hy⟩
  cross_adj := fun i j hne u hu v hv ↦ by
    rcases hu with ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rcases hv with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    let e := SimpleGraph.FinVertexLabeledGraph.plugIso C R X
    rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply,
      SimpleGraph.LabeledGraph.plug_adj_inr_inr]
    exact pm.cross_adj i j hne x hx y hy
  isModule := fun {z} hz {u v} hu hv ↦ by
    let e := SimpleGraph.FinVertexLabeledGraph.plugIso C R X
    rcases Set.mem_iUnion.mp hu with ⟨ku, _, ⟨xu, hxu, rfl⟩, rfl⟩
    rcases Set.mem_iUnion.mp hv with ⟨kv, _, ⟨xv, hxv, rfl⟩, rfl⟩
    rw [← e.map_adj_iff, ← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
    cases hze : e z with
    | inl _ =>
      rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
    | inr xz =>
      rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      have hxz : xz ∉ pm.support := fun hmem ↦ hz (by
        rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
        exact Set.mem_iUnion.mpr ⟨k, .inr xz, ⟨xz, hk, rfl⟩,
          e.injective ((e.apply_symm_apply _).trans hze.symm)⟩)
      exact pm.isModule hxz (Set.mem_iUnion.mpr ⟨ku, hxu⟩) (Set.mem_iUnion.mpr ⟨kv, hxv⟩)

/-- `delEdgesBetween` on a right-lifted prime module commutes with `contextPlug C R ·`. -/
public noncomputable def delEdgesBetween_plugRight_iso (C : Graph) (R : Set (Fin C.card))
    {X : Graph} {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule X M P) (i₀ : Fin M) :
    GraphIso
      (delEdgesBetween (contextPlug C R X) ((primeModulePlugRight C R pm).fiber i₀)
        ((primeModulePlugRight C R pm).support \ (primeModulePlugRight C R pm).fiber i₀))
      (contextPlug C R (delEdgesBetween X (pm.fiber i₀) (pm.support \ pm.fiber i₀))) := by
  let e1 := SimpleGraph.FinVertexLabeledGraph.plugIso C R X
  let e2 := SimpleGraph.FinVertexLabeledGraph.plugIso C R
    (delEdgesBetween X (pm.fiber i₀) (pm.support \ pm.fiber i₀))
  let pm' := primeModulePlugRight C R pm
  have hfib : ∀ w, w ∈ pm'.fiber i₀ ↔ ∃ x ∈ pm.fiber i₀, e1 w = .inr x := fun w ↦
    ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h ▸ e1.apply_symm_apply _⟩,
      fun ⟨x, hx, hw⟩ ↦ ⟨.inr x, ⟨x, hx, rfl⟩,
        e1.injective ((e1.apply_symm_apply _).trans hw.symm)⟩⟩
  have hrest : ∀ w, w ∈ pm'.support \ pm'.fiber i₀ ↔
      ∃ x ∈ pm.support \ pm.fiber i₀, e1 w = .inr x := fun w ↦ by
    refine ⟨fun ⟨hw, hwn⟩ ↦ ?_, fun ⟨x, ⟨hxs, hxn⟩, hw⟩ ↦ ?_⟩
    · rcases Set.mem_iUnion.mp hw with ⟨k, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨Set.mem_iUnion.mpr ⟨k, hx⟩, fun hxi ↦ hwn ⟨.inr x, ⟨x, hxi, rfl⟩, rfl⟩⟩,
        e1.apply_symm_apply _⟩
    · rcases Set.mem_iUnion.mp hxs with ⟨k, hk⟩
      refine ⟨Set.mem_iUnion.mpr ⟨k, .inr x, ⟨x, hk, rfl⟩,
        e1.injective ((e1.apply_symm_apply _).trans hw.symm)⟩, fun hwi ↦ ?_⟩
      rcases (hfib w).mp hwi with ⟨x', hx',
        hw'⟩; rw [hw] at hw'; cases Sum.inr.inj hw'; exact hxn hx'
  have hlf : ∀ w c, e1 w = .inl c → w ∉ pm'.fiber i₀ ∧ w ∉ pm'.support \ pm'.fiber i₀ :=
    fun w c hw ↦ ⟨(fun h ↦ by rcases (hfib w).mp h with ⟨_, _, he⟩; rw [hw] at he; cases he),
      (fun h ↦ by rcases (hrest w).mp h with ⟨_, _, he⟩; rw [hw] at he; cases he)⟩
  have hrf : ∀ w x, e1 w = .inr x → (w ∈ pm'.fiber i₀ ↔ x ∈ pm.fiber i₀) ∧
      (w ∈ pm'.support \ pm'.fiber i₀ ↔ x ∈ pm.support \ pm.fiber i₀) := fun w x hw ↦
    ⟨by rw [hfib w]; exact ⟨fun ⟨x', hx', he⟩ ↦ by rw [hw] at he; cases Sum.inr.inj he; exact hx',
        fun hx ↦ ⟨x, hx, hw⟩⟩,
      by rw [hrest w]; exact ⟨fun ⟨x', hx', he⟩ ↦ by rw [hw] at he; cases Sum.inr.inj he; exact hx',
        fun hx ↦ ⟨x, hx, hw⟩⟩⟩
  let eId : Fin C.card ⊕ Fin X.card ≃
      Fin C.card ⊕ Fin (delEdgesBetween X (pm.fiber i₀) (pm.support \ pm.fiber i₀)).card :=
    Equiv.refl _
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans (eId.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (contextPlug C R X).card,
        (contextPlug C R (delEdgesBetween X (pm.fiber i₀) (pm.support \ pm.fiber i₀))).graph.Adj
          (e2.symm (eId (e1 u))) (e2.symm (eId (e1 v))) ↔
        ((contextPlug C R X).graph.Adj u v ∧
          ¬ ((u ∈ pm'.fiber i₀ ∧ v ∈ pm'.support \ pm'.fiber i₀) ∨
            (u ∈ pm'.support \ pm'.fiber i₀ ∧ v ∈ pm'.fiber i₀))) from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    cases hu : e1 u with
    | inl cu =>
      obtain ⟨huf, hur⟩ := hlf u cu hu
      cases hv : e1 v with
      | inl cv =>
        change (C.toLabeledGraph.plug R _).graph.Adj (.inl cu) (.inl cv) ↔ _
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        tauto
      | inr xv =>
        change cu ∈ R ↔ (C.toLabeledGraph.plug R X.toLabeledGraph).graph.Adj (.inl cu) (.inr xv) ∧ _
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]; tauto
    | inr xu =>
      cases hv : e1 v with
      | inl cv =>
        obtain ⟨hvf, hvr⟩ := hlf v cv hv
        change cv ∈ R ↔ (C.toLabeledGraph.plug R X.toLabeledGraph).graph.Adj (.inr xu) (.inl cv) ∧ _
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]; tauto
      | inr xv =>
        obtain ⟨huf, hur⟩ := hrf u xu hu; obtain ⟨hvf, hvr⟩ := hrf v xv hv
        change (delEdgesBetween X (pm.fiber i₀) (pm.support \ pm.fiber i₀)).graph.Adj xu xv ↔ _
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, delEdgesBetween_adj, huf, hur, hvf, hvr]
  · intro u₀
    suffices ∀ u : Fin (contextPlug C R X).card,
        (contextPlug C R (delEdgesBetween X (pm.fiber i₀)
          (pm.support \ pm.fiber i₀))).toLabeledGraph.label (e2.symm (eId (e1 u))) =
        (contextPlug C R X).toLabeledGraph.label u from this u₀
    intro u; rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]; cases e1 u <;> rfl

/-- Any `GSplusStep H₁ H₂` introducing a bad prime connector of size `M` factors through a prime
module `pm` of `H₁` and a zero-measure tail chain to `H₂`. -/
public theorem ssdrStep_factor_primeModule {G H₁ H₂ : Graph} (s : GSplusStep H₁ H₂) {M : ℕ}
    (hM : M ∈ s.intro G) :
    ∃ (P : SimpleGraph (Fin M)) (pm : PrimeModule H₁ M P) (i₀ : Fin M)
      (c_tail : GSplusChain (delEdgesBetween H₁ (pm.fiber i₀) (pm.support \ pm.fiber i₀)) H₂),
      ¬ IsSubconnector P G ∧ s.intro G = {M} ∧ c_tail.measure G = 0 := by
  classical
  cases s with
  | aidrStep _ _ _ _ _ => simp at hM
  | ssurStep _ _ _ _ _ _ _ _ _ => simp at hM
  | pdrStep _ _ _ _ _ _ _ _ _ _ => simp at hM
  | ssdrStep C R B S A hS hA e1 e2 =>
    rw [GSplusStep.intro_ssdrStep] at hM ⊢
    rcases ssdrBadIntro_dichotomy G B S with ⟨h0, _⟩ |
        ⟨m, P, pm0, i₀, _, _, _, hns, hfib, hsing, _, _, _⟩
    · rw [h0] at hM; simp at hM
    · have hmM : m = M := by rw [hsing, Multiset.mem_singleton] at hM; exact hM.symm
      subst hmM
      obtain ⟨pmX, S_out, ⟨eDelX⟩, hS0⟩ := ssdr_primeModule_factor (G := G) hA pm0 i₀ hfib
      let pmC := primeModulePlugRight C R pmX
      let pm := primeModulePullback e1 pmC
      have hpm_rest : pm.support \ pm.fiber i₀ = e1.toEquiv ⁻¹' (pmC.support \ pmC.fiber i₀) := by
        ext v
        rw [Set.mem_sdiff, Set.mem_preimage, Set.mem_sdiff, PrimeModule.support_def,
          PrimeModule.support_def]
        simp only [Set.mem_iUnion]
        rfl
      have hDel1 : GraphIso (delEdgesBetween H₁ (pm.fiber i₀) (pm.support \ pm.fiber i₀))
          (contextPlug C R (contextPlug B S_out A)) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpm_rest]; rfl)).trans
          ((delEdgesBetween_iso_preimage e1 (pmC.fiber i₀) (pmC.support \ pmC.fiber i₀)).trans
            ((delEdgesBetween_plugRight_iso C R pmX i₀).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eDelX (fun _ ↦ Iff.rfl))))
      by_cases hSout : S_out.Nonempty
      · let s_tail : GSplusStep (delEdgesBetween H₁ (pm.fiber i₀) (pm.support \ pm.fiber i₀)) H₂ :=
          .ssdrStep C R B S_out A hSout hA hDel1 e2
        exact ⟨P, pm, i₀, .single s_tail, hns, hsing, by simp [s_tail, hS0]⟩
      · have hSout_emp : S_out = ∅ := Set.not_nonempty_iff_eq_empty.mp hSout
        have ePar : GraphIso (contextPlug B S_out A) (parGraph B A) := by
          rw [hSout_emp]; exact SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet B A
        have eFinal : GraphIso (delEdgesBetween H₁ (pm.fiber i₀) (pm.support \ pm.fiber i₀)) H₂ :=
          (hDel1.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) ePar (fun _ ↦ Iff.rfl))).trans e2.symm
        exact ⟨P, pm, i₀, .iso eFinal, hns, hsing, GSplusChain.measure_iso G eFinal⟩

end

end Papers.arxiv_2012_01102
