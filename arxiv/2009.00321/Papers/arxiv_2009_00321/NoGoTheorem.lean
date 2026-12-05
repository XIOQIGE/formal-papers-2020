module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Patrick Fraser, Nuriya Nurgalieva, Lídia del Rio, "Quantum epistemology and constructivism",
   arXiv:2009.00321v2, https://arxiv.org/abs/2009.00321,
   DOI: https://doi.org/10.1007/s10992-023-09717-4. Original paper copyright (c) 2020-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2009_00321.EpistemicLogic
public import Papers.arxiv_2009_00321.FrauchigerRenner

/-!
# Incompatibility of Quantum Epistemology with Enriched Constructivism

Formalization of the main results of `arXiv:2009.00321v2` (Section 2.2, Theorem 2 and Corollary 1,
and Appendix A proof of Theorem 2) inside the minimal intuitionistic and quantum-logic-compatible
proof system $\Sigma$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 2 (`thm_counterinstance_EQ_inconsistent`, `thm_counterinstance_ES_inconsistent`,
  `thm_counterinstance_EC_inconsistent`, `thm_our_result`,
  `thm_counterinstance_inconsistent_gammaConstPlus`)**: purely syntactic derivations in $\Sigma$
  showing that:
  1. a counter-instance $\neg\mathbf{EQ}$ is inconsistent with **CONST**;
  2. a counter-instance $\neg\mathbf{ES}$ is inconsistent with
     $\Gamma_{\mathrm{Const}}^+ \setminus \Gamma_{\mathrm{Const}} = \mathbf{DIST} \cup
     \mathbf{NCK}$;
  3. a counter-instance $\neg\mathbf{EC}$ is inconsistent with $\Gamma_{\mathrm{Const}}^+$.
  In the **EC** derivation, Step 2 (`¬¬ (K_α K_β p ∧ ¬ K_α p) ⊢_Σ ¬¬ K_α K_β p, ¬¬¬ K_α p`) is
  proved directly inside $\Sigma$ via `CE`, double Contraposition, and Modus Ponens
  (`sigmaDerives_double_neg_and_left`, `sigmaDerives_double_neg_and_right`).
- **Corollary 1 (`cor_Q_or_C_false`, `cor_Q_or_C_false_of_subset`, `cor_Q_or_C_false_model`)**:
  any consistent theory of quantum epistemology satisfying Theorem 1, **DIST**, and **NCK** is
  inconsistent with $\Gamma_{\mathrm{Const}}$ in $\Sigma$ and violates either **EQ** or **EC**
  (equivalently, one of **Q** or **C** fails), together with a direct semantic corollary on any
  four-qubit Hardy-state realization `RealizesQuantumProtocol hardyState M` and a syntactic
  non-vacuity witness (`exists_consistent_quantum_epistemology_dist_nck`).

## Main declarations

- `Papers.arxiv_2009_00321.thm_counterinstance_EQ_inconsistent`,
  `Papers.arxiv_2009_00321.thm_counterinstance_ES_inconsistent`,
  `Papers.arxiv_2009_00321.thm_counterinstance_EC_inconsistent`,
  `Papers.arxiv_2009_00321.thm_our_result`,
  `Papers.arxiv_2009_00321.thm_counterinstance_inconsistent_gammaConstPlus`: Theorem 2.
- `Papers.arxiv_2009_00321.cor_Q_or_C_false`,
  `Papers.arxiv_2009_00321.cor_Q_or_C_false_of_subset`,
  `Papers.arxiv_2009_00321.cor_Q_or_C_false_model`: Corollary 1 (syntactic and Hardy-state model
  forms).
- `Papers.arxiv_2009_00321.exists_consistent_quantum_epistemology_dist_nck`: non-vacuity witness
  for the syntactic hypotheses of Corollary 1.
-/

public section

namespace Papers.arxiv_2009_00321

universe u v w

/-! ### Theorem 2 (`thm:our-result`): Syntactic Inconsistency in $\Sigma$ -/

section TheoremTwo

variable {Agent : Type u} {Atom : Type v}

/-- **Theorem 2, Part 1 (`EQ`):** A counter-instance $\neg\mathbf{EQ}$ (`¬ (p → ◇ K_α p)`) is
syntactically inconsistent with **CONST** in $\Sigma$. -/
theorem thm_counterinstance_EQ_inconsistent (α : Agent) (p : Atom) :
    SigmaInconsistent (constSet Agent Atom ∪ {negEQ α p}) := by
  let Γ : Set (Formula Agent Atom) := constSet Agent Atom ∪ {negEQ α p}
  -- Step 1: p → ◇ K_α p (CONST)
  have h1 : SigmaDerives Γ (eqAxiom α p) :=
    .hyp (Or.inl (constAxiom_mem_constSet α (.atom p)))
  -- Step 2: ¬ (p → ◇ K_α p) (¬EQ)
  have h2 : SigmaDerives Γ (eqAxiom α p).neg :=
    .hyp (Or.inr rfl)
  -- Step 3: φ_p ∧ ¬ φ_p (CI)
  exact ⟨eqAxiom α p, .ci h1 h2⟩

/-- **Theorem 2, Part 2 (`ES`):** A counter-instance $\neg\mathbf{ES}$
(`¬¬ (K_α p ∧ K_α (¬ p))`) is syntactically inconsistent with
$\Gamma_{\mathrm{Const}}^+ \setminus \Gamma_{\mathrm{Const}} = \mathbf{DIST} \cup \mathbf{NCK}$
in $\Sigma$. -/
theorem thm_counterinstance_ES_inconsistent (α : Agent) (p : Atom) :
    SigmaInconsistent ((gammaConstPlus Agent Atom \ gammaConst Agent Atom) ∪ {negES α p}) := by
  rw [gammaConstPlus_sdiff_gammaConst]
  let Γ : Set (Formula Agent Atom) := (distSet Agent Atom ∪ nckSet Agent Atom) ∪ {negES α p}
  -- Step 1: ¬ K_α (p ∧ ¬ p) (NCK)
  have h1 : SigmaDerives Γ (((Formula.atom p).and (Formula.atom p).neg).knows α).neg :=
    .hyp (Or.inl (Or.inr (nckAxiom_mem_nckSet α (.atom p))))
  -- Step 2: ¬¬ (K_α p ∧ K_α (¬ p)) (¬ES)
  have h2 :
      SigmaDerives Γ (((Formula.atom p).knows α).and ((Formula.atom p).neg.knows α)).neg.neg :=
    .hyp (Or.inr rfl)
  -- Step 3: ¬¬ K_α (p ∧ ¬ p) (2, DIST, double Contraposition, MP)
  have hdist : SigmaDerives Γ (distAxiom α (Formula.atom p) (Formula.atom p).neg) :=
    .hyp (Or.inl (Or.inl (distAxiom_mem_distSet α (Formula.atom p) (Formula.atom p).neg)))
  have h3 : SigmaDerives Γ (((Formula.atom p).and (Formula.atom p).neg).knows α).neg.neg :=
    .mp (sigmaDerives_double_neg_imp_double_neg hdist) h2
  -- Step 4: ψ_p ∧ ¬ ψ_p where ψ_p := ¬ K_α (p ∧ ¬ p) (1, 3, CI)
  exact ⟨(((Formula.atom p).and (Formula.atom p).neg).knows α).neg, .ci h1 h3⟩

/-- **Theorem 2, Part 3 (`EC`):** A counter-instance $\neg\mathbf{EC}$
(`¬¬ (K_α K_β p ∧ ¬ K_α p)`) is syntactically inconsistent with $\Gamma_{\mathrm{Const}}^+$ in
$\Sigma$. -/
theorem thm_counterinstance_EC_inconsistent (α β : Agent) (p : Atom) :
    SigmaInconsistent (gammaConstPlus Agent Atom ∪ {negEC α β p}) := by
  let Γ : Set (Formula Agent Atom) := gammaConstPlus Agent Atom ∪ {negEC α β p}
  let fp : Formula Agent Atom := .atom p
  let kβp : Formula Agent Atom := fp.knows β
  let kαp : Formula Agent Atom := fp.knows α
  let kβnp : Formula Agent Atom := fp.neg.knows β
  -- Step 1: ¬¬ (K_α K_β p ∧ ¬ K_α p) (¬EC)
  have h1 : SigmaDerives Γ ((kβp.knows α).and kαp.neg).neg.neg :=
    .hyp (Or.inr rfl)
  -- Steps 2–5 (derivable in Σ via CE + double Contraposition + MP):
  -- ¬¬ K_α K_β p and ¬¬¬ K_α p
  have h4 : SigmaDerives Γ (kβp.knows α).neg.neg :=
    sigmaDerives_double_neg_and_left h1
  have h5 : SigmaDerives Γ kαp.neg.neg.neg :=
    sigmaDerives_double_neg_and_right h1
  -- Steps 6–7: ¬ K_α p (5, TNE, MP)
  have h7 : SigmaDerives Γ kαp.neg :=
    .mp (.tne kαp) h5
  -- Step 8: ¬ p (7, Lemma 1)
  have h8 : SigmaDerives Γ fp.neg :=
    (lem_neg_phi α fp).cut (by
      intro θ hθ
      rcases hθ with hgc | rfl
      · exact .hyp (Or.inl (gammaConst_subset_gammaConstPlus hgc))
      · exact h7)
  -- Steps 9–10: ¬¬ K_β (¬ p) (8, FITCH for β, MP)
  have h9 : SigmaDerives Γ (fitchAxiom β fp.neg) :=
    (thm_fitch_intuitionistic β fp.neg).mono
      (gammaConst_subset_gammaConstPlus.trans Set.subset_union_left)
  have h10 : SigmaDerives Γ kβnp.neg.neg :=
    .mp h9 h8
  -- Step 11: ¬¬ K_α K_β (¬ p) (10, Lemma 2)
  have h11 : SigmaDerives Γ (kβnp.knows α).neg.neg :=
    (lem_K_KK α β fp.neg).cut (by
      intro θ hθ
      rcases hθ with hgc | rfl
      · exact .hyp (Or.inl (gammaConst_subset_gammaConstPlus hgc))
      · exact h10)
  -- Step 12: (¬¬ K_α K_β p) ∧ (¬¬ K_α K_β (¬ p)) (4, 11, CI)
  have h12 : SigmaDerives Γ ((kβp.knows α).neg.neg.and (kβnp.knows α).neg.neg) :=
    .ci h4 h11
  -- Step 13: ¬¬ K_α (K_β p ∧ K_β (¬ p)) (12, Lemma 3)
  have h13 : SigmaDerives Γ ((kβp.and kβnp).knows α).neg.neg :=
    (lem_negneg_dist α kβp kβnp).cut (by
      intro θ hθ
      rcases hθ with hgp | rfl
      · exact .hyp (Or.inl hgp)
      · exact h12)
  -- Steps 14–16: ¬ K_β (p ∧ ¬ p) → ¬ (K_β p ∧ K_β (¬ p)) (DIST, Contraposition, MP)
  have h14 : SigmaDerives Γ (distAxiom β fp fp.neg) :=
    .hyp (Or.inl (distSet_subset_gammaConstPlus (distAxiom_mem_distSet β fp fp.neg)))
  have h16 : SigmaDerives Γ (((fp.and fp.neg).knows β).neg.imp (kβp.and kβnp).neg) :=
    .mp (.contrapos (kβp.and kβnp) ((fp.and fp.neg).knows β)) h14
  -- Steps 17–18: ¬ (K_β p ∧ K_β (¬ p)) (16, NCK, MP)
  have h17 : SigmaDerives Γ (nckAxiom β fp) :=
    .hyp (Or.inl (nckSet_subset_gammaConstPlus (nckAxiom_mem_nckSet β fp)))
  have h18 : SigmaDerives Γ (kβp.and kβnp).neg :=
    .mp h16 h17
  -- Steps 19–20: ¬¬ K_α (¬ (K_β p ∧ K_β (¬ p))) (18, FITCH for α, MP)
  have h19 : SigmaDerives Γ (fitchAxiom α (kβp.and kβnp).neg) :=
    (thm_fitch_intuitionistic α (kβp.and kβnp).neg).mono
      (gammaConst_subset_gammaConstPlus.trans Set.subset_union_left)
  have h20 : SigmaDerives Γ ((kβp.and kβnp).neg.knows α).neg.neg :=
    .mp h19 h18
  -- Step 21: (¬¬ K_α (K_β p ∧ K_β (¬ p))) ∧ (¬¬ K_α (¬ (K_β p ∧ K_β (¬ p)))) (13, 20, CI)
  have h21 : SigmaDerives Γ
      (((kβp.and kβnp).knows α).neg.neg.and ((kβp.and kβnp).neg.knows α).neg.neg) :=
    .ci h13 h20
  -- Step 22: ¬¬ K_α ((K_β p ∧ K_β (¬ p)) ∧ ¬ (K_β p ∧ K_β (¬ p))) (21, Lemma 3)
  let c : Formula Agent Atom := kβp.and kβnp
  have h22 : SigmaDerives Γ ((c.and c.neg).knows α).neg.neg :=
    (lem_negneg_dist α c c.neg).cut (by
      intro θ hθ
      rcases hθ with hgp | rfl
      · exact .hyp (Or.inl hgp)
      · exact h21)
  -- Step 23: ¬ K_α ((K_β p ∧ K_β (¬ p)) ∧ ¬ (K_β p ∧ K_β (¬ p))) (NCK)
  have h23 : SigmaDerives Γ ((c.and c.neg).knows α).neg :=
    .hyp (Or.inl (nckSet_subset_gammaConstPlus (nckAxiom_mem_nckSet α c)))
  -- Step 24: ξ_p ∧ ¬ ξ_p where ξ_p := ¬ K_α (c ∧ ¬ c) (23, 22, CI)
  exact ⟨((c.and c.neg).knows α).neg, .ci h23 h22⟩

/-- **Theorem 2 (`thm:our-result`):** Any counter-instance to **EQ**, **ES**, or **EC** is
syntactically inconsistent with $\Gamma_{\mathrm{Const}}^+$ in $\Sigma$; specifically,
$\neg\mathbf{EQ}$ contradicts **CONST**, $\neg\mathbf{ES}$ contradicts
$\Gamma_{\mathrm{Const}}^+ \setminus \Gamma_{\mathrm{Const}}$, and $\neg\mathbf{EC}$ contradicts
$\Gamma_{\mathrm{Const}}^+$. -/
theorem thm_our_result (α β : Agent) (p : Atom) :
    SigmaInconsistent (constSet Agent Atom ∪ {negEQ α p}) ∧
    SigmaInconsistent ((gammaConstPlus Agent Atom \ gammaConst Agent Atom) ∪ {negES α p}) ∧
    SigmaInconsistent (gammaConstPlus Agent Atom ∪ {negEC α β p}) ∧
    SigmaInconsistent (gammaConstPlus Agent Atom ∪ {negEQ α p}) ∧
    SigmaInconsistent (gammaConstPlus Agent Atom ∪ {negES α p}) := by
  refine ⟨thm_counterinstance_EQ_inconsistent α p,
    thm_counterinstance_ES_inconsistent α p,
    thm_counterinstance_EC_inconsistent α β p, ?_, ?_⟩
  · exact (thm_counterinstance_EQ_inconsistent α p).mono
      (Set.union_subset_union_left _ constSet_subset_gammaConstPlus)
  · exact (thm_counterinstance_ES_inconsistent α p).mono
      (Set.union_subset_union_left _ Set.sdiff_subset)

/-- Combined theory-level formulation of **Theorem 2**: any theory `Δ` deriving a counter-instance
to at least one of **EQ**, **ES**, or **EC** is inconsistent with $\Gamma_{\mathrm{Const}}^+$ in
$\Sigma$. -/
theorem thm_counterinstance_inconsistent_gammaConstPlus {Δ : Set (Formula Agent Atom)}
    (hFR : ∃ (α β : Agent) (p : Atom),
      SigmaDerives Δ (negEQ α p) ∨ SigmaDerives Δ (negES α p) ∨
        SigmaDerives Δ (negEC α β p)) :
    SigmaInconsistent (Δ ∪ gammaConstPlus Agent Atom) := by
  rcases hFR with ⟨α, β, p, hQ | hS | hC⟩
  · exact (thm_our_result α β p).2.2.2.1.cut (by
      intro θ hθ
      rcases hθ with hgp | rfl
      · exact .hyp (Or.inr hgp)
      · exact hQ.mono Set.subset_union_left)
  · exact (thm_our_result α β p).2.2.2.2.cut (by
      intro θ hθ
      rcases hθ with hgp | rfl
      · exact .hyp (Or.inr hgp)
      · exact hS.mono Set.subset_union_left)
  · exact (thm_counterinstance_EC_inconsistent α β p).cut (by
      intro θ hθ
      rcases hθ with hgp | rfl
      · exact .hyp (Or.inr hgp)
      · exact hC.mono Set.subset_union_left)

end TheoremTwo

/-! ### Corollary 1 (`cor:Q-or-C-false`) -/

section CorollaryOne

variable {Agent : Type u} {Atom : Type v}

/-- **Corollary 1 (`cor:Q-or-C-false`, syntactic form in $\Sigma$):** If a consistent theory `Δ` of
quantum epistemology satisfies Theorem 1 (deriving a counter-instance to at least one of **EQ**,
**ES**, or **EC**) together with **DIST** and **NCK**, then:
1. `Δ ∪ Γ_Const` is inconsistent in $\Sigma$; and
2. `Δ` derives a counter-instance to **EQ** or **EC** (so one of **Q** or **C** fails). -/
theorem cor_Q_or_C_false {Δ : Set (Formula Agent Atom)}
    (hFR : ∃ (α β : Agent) (p : Atom),
      SigmaDerives Δ (negEQ α p) ∨ SigmaDerives Δ (negES α p) ∨
        SigmaDerives Δ (negEC α β p))
    (hdist : ∀ θ ∈ distSet Agent Atom, SigmaDerives Δ θ)
    (hnck : ∀ θ ∈ nckSet Agent Atom, SigmaDerives Δ θ)
    (hcons : ¬ SigmaInconsistent Δ) :
    SigmaInconsistent (Δ ∪ gammaConst Agent Atom) ∧
      ∃ (α β : Agent) (p : Atom),
        SigmaDerives Δ (negEQ α p) ∨ SigmaDerives Δ (negEC α β p) := by
  constructor
  · exact (thm_counterinstance_inconsistent_gammaConstPlus hFR).cut (by
      intro θ hθ
      rcases hθ with hΔ | (hgc | (hd | hn))
      · exact .hyp (Or.inl hΔ)
      · exact .hyp (Or.inr hgc)
      · exact (hdist θ hd).mono Set.subset_union_left
      · exact (hnck θ hn).mono Set.subset_union_left)
  · rcases hFR with ⟨α, β, p, hQ | hS | hC⟩
    · exact ⟨α, β, p, Or.inl hQ⟩
    · exfalso
      apply hcons
      exact (thm_counterinstance_ES_inconsistent α p).cut (by
        intro θ hθ
        rw [gammaConstPlus_sdiff_gammaConst] at hθ
        rcases hθ with (hd | hn) | rfl
        · exact hdist θ hd
        · exact hnck θ hn
        · exact hS)
    · exact ⟨α, β, p, Or.inr hC⟩

/-- Convenience specialization of **Corollary 1** when `distSet ⊆ Δ` and `nckSet ⊆ Δ`. -/
theorem cor_Q_or_C_false_of_subset {Δ : Set (Formula Agent Atom)}
    (hFR : ∃ (α β : Agent) (p : Atom),
      SigmaDerives Δ (negEQ α p) ∨ SigmaDerives Δ (negES α p) ∨
        SigmaDerives Δ (negEC α β p))
    (hdist : distSet Agent Atom ⊆ Δ)
    (hnck : nckSet Agent Atom ⊆ Δ)
    (hcons : ¬ SigmaInconsistent Δ) :
    SigmaInconsistent (Δ ∪ gammaConst Agent Atom) ∧
      ∃ (α β : Agent) (p : Atom),
        SigmaDerives Δ (negEQ α p) ∨ SigmaDerives Δ (negEC α β p) :=
  cor_Q_or_C_false hFR (fun _ h ↦ .hyp (hdist h)) (fun _ h ↦ .hyp (hnck h)) hcons

/-- **Corollary 1 (`cor:Q-or-C-false`, coupled four-qubit Hardy-state model form):** In any
epistemic realization `RealizesQuantumProtocol hardyState M` validating **DIST** and **NCK**,
`M` cannot validate $\Gamma_{\mathrm{Const}}$ and at least one of **EQ** or **EC** fails. -/
theorem cor_Q_or_C_false_model {W : Type w} (M : EpistemicModel FRAgent FRProp W)
    (hFR : RealizesQuantumProtocol hardyState M)
    (hdist : M.Validates (distSet FRAgent FRProp))
    (hnck : M.Validates (nckSet FRAgent FRProp)) :
    ¬ M.Validates (gammaConst FRAgent FRProp) ∧
      (¬ M.SatisfiesEQ ∨ ¬ M.SatisfiesEC) := by
  obtain ⟨α, β, p, w₀, hci⟩ := frauchiger_renner_exists_counterinstance M hFR
  let Δ : Set (Formula FRAgent FRProp) := {θ | M.Sat w₀ θ}
  have hFRΔ : ∃ (α' β' : FRAgent) (p' : FRProp),
      SigmaDerives Δ (negEQ α' p') ∨ SigmaDerives Δ (negES α' p') ∨
        SigmaDerives Δ (negEC α' β' p') := by
    refine ⟨α, β, p, ?_⟩
    rcases hci with hQ | hS | hC
    · exact Or.inl (.hyp hQ)
    · exact Or.inr (Or.inl (.hyp hS))
    · exact Or.inr (Or.inr (.hyp hC))
  have hdistΔ : distSet FRAgent FRProp ⊆ Δ := fun θ hθ ↦ hdist θ hθ w₀
  have hnckΔ : nckSet FRAgent FRProp ⊆ Δ := fun θ hθ ↦ hnck θ hθ w₀
  have hconsΔ : ¬ SigmaInconsistent Δ :=
    M.not_sigmaInconsistent_of_sat w₀ (fun _ h ↦ h)
  obtain ⟨hincons, ⟨α', β', p', hor⟩⟩ :=
    cor_Q_or_C_false_of_subset hFRΔ hdistΔ hnckΔ hconsΔ
  constructor
  · intro hgc
    exact M.not_sigmaInconsistent_of_sat w₀ (by
      intro θ hθ
      rcases hθ with hΔ | hγ
      · exact hΔ
      · exact hgc θ hγ w₀) hincons
  · rcases hor with hQ' | hC'
    · left
      intro hEQ
      exact (M.sigmaDerives_sat_sound w₀ (fun _ h ↦ h) hQ') (hEQ α' p' w₀)
    · right
      intro hEC
      exact (M.sigmaDerives_sat_sound w₀ (fun _ h ↦ h) hC') (hEC α' β' p' w₀)

private def twoAgentEval : Formula FRAgent FRProp → Bool
  | .atom _ => true
  | .neg φ => (twoAgentEval φ)ᶜ
  | .imp φ ψ => twoAgentEval φ ⇨ twoAgentEval ψ
  | .and φ ψ => twoAgentEval φ ⊓ twoAgentEval ψ
  | .or φ ψ => twoAgentEval φ ⊔ twoAgentEval ψ
  | .box φ => twoAgentEval φ
  | .dia φ => twoAgentEval φ
  | .knows .wigner (.atom _) => false
  | .knows _ φ => twoAgentEval φ

private def twoAgentValuation : HeytingValuation FRAgent FRProp Bool where
  eval := twoAgentEval
  eval_neg _ := rfl
  eval_imp _ _ := rfl
  eval_and _ _ := rfl
  eval_or _ _ := rfl

private lemma twoAgentEval_knows_le (α : FRAgent) (φ : Formula FRAgent FRProp) :
    twoAgentEval (φ.knows α) ≤ twoAgentEval φ := by
  cases α <;> cases φ <;> simp [twoAgentEval]

private lemma twoAgentEval_dist (α : FRAgent) (φ ψ : Formula FRAgent FRProp) :
    twoAgentEval (distAxiom α φ ψ) = ⊤ := by
  change (twoAgentEval (φ.knows α) ⊓ twoAgentEval (ψ.knows α)) ⇨
    twoAgentEval ((φ.and ψ).knows α) = ⊤
  have hrhs : twoAgentEval ((φ.and ψ).knows α) = twoAgentEval φ ⊓ twoAgentEval ψ := by
    cases α <;> rfl
  rw [hrhs, himp_eq_top_iff]
  exact inf_le_inf (twoAgentEval_knows_le α φ) (twoAgentEval_knows_le α ψ)

private lemma twoAgentEval_nck (α : FRAgent) (φ : Formula FRAgent FRProp) :
    twoAgentEval (nckAxiom α φ) = ⊤ := by
  change (twoAgentEval ((φ.and φ.neg).knows α))ᶜ = ⊤
  have h1 : twoAgentEval ((φ.and φ.neg).knows α) = twoAgentEval φ ⊓ (twoAgentEval φ)ᶜ := by
    cases α <;> rfl
  rw [h1, inf_compl_eq_bot]
  rfl

/-- **Non-vacuity witness for Corollary 1 (`cor_Q_or_C_false`):** Exhibits a concrete consistent
syntactic theory `Δ` containing **DIST**, **NCK**, and a counter-instance `negEC .wigner .alice
.wOk`, verifying that the syntactic hypotheses of Corollary 1 are jointly satisfiable. -/
theorem exists_consistent_quantum_epistemology_dist_nck :
    ∃ Δ : Set (Formula FRAgent FRProp),
      (∃ (α β : FRAgent) (p : FRProp),
        SigmaDerives Δ (negEQ α p) ∨ SigmaDerives Δ (negES α p) ∨
          SigmaDerives Δ (negEC α β p)) ∧
      distSet FRAgent FRProp ⊆ Δ ∧
      nckSet FRAgent FRProp ⊆ Δ ∧
      ¬ SigmaInconsistent Δ := by
  let Δ : Set (Formula FRAgent FRProp) :=
    distSet FRAgent FRProp ∪ nckSet FRAgent FRProp ∪ {negEC .wigner .alice .wOk}
  refine ⟨Δ, ⟨.wigner, .alice, .wOk, Or.inr (Or.inr (.hyp (Or.inr rfl)))⟩,
    Set.subset_union_left.trans Set.subset_union_left,
    Set.subset_union_right.trans Set.subset_union_left, ?_⟩
  apply not_sigmaInconsistent_of_heyting twoAgentValuation
  intro θ hθ
  rcases hθ with (⟨α, φ, ψ, rfl⟩ | ⟨α, φ, rfl⟩) | rfl
  · exact twoAgentEval_dist α φ ψ
  · exact twoAgentEval_nck α φ
  · rfl

end CorollaryOne

end Papers.arxiv_2009_00321
