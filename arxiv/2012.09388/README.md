# Formalization of PAL·S5 in Proof Assistant (`arXiv:2012.09388v1`)

Lean 4 (`v4.36.0`) formalization of Jiatu Li, *Formalization of PAL$\cdot$S5 in Proof Assistant*
(`arXiv:2012.09388v1`). All definitions, intermediate lemmas, reduction axioms, soundness, the
Recursion Theorem (Theorem 1), and the Completeness Theorem (Theorem 2) for multi-agent modal
logic S5 with Public Announcement Logic (PAL) modalities are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Formalization of PAL$\cdot$S5 in Proof Assistant*
- **Author(s)**: Jiatu Li
- **Copyright**: Copyright © 2020 Jiatu Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09388v1 (`arXiv:2012.09388v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2012_09388` and are exported through the root
module `Papers/arxiv_2012_09388.lean`:

- **`Papers/arxiv_2012_09388/Defs.lean`** — PAL syntax (`Sentence`), derived connectives
  (`neg`, `verum`, `and`, `or`, `iff`, `diamond`, `bigAnd`), static fragment (`Sentence.Static`),
  multi-agent S5 Kripke models (`Worlds`), edge-isolation predicate restriction (`Worlds.restrict`)
  and its semantic equivalence with classical world-removal subtype restriction
  (`evaluate_restrict_iff_restrictSubtype`), model isomorphism and universe-lifting invariance
  (`evaluate_of_iso`, `evaluate_ulift`), semantic evaluation (`evaluate`), validity (`Tautology`),
  and logical equivalence (`LogEquiv`) with equivalence and congruence lemmas.
- **`Papers/arxiv_2012_09388/Dynamic.lean`** — All four PAL reduction axioms (Equation (1):
  `recursion_atomProp`, `recursion_perp`, `recursion_imply`, `recursion_box`, plus Footnote 4's
  `recursion_box_alt`), computable announcement elimination (`reduceAnnounce`, `reduce`),
  `reduction_lemma`, and **Theorem 1** (`reduction_dynamics`, plus arbitrary-universe
  `reduction_dynamics_univ`).
- **`Papers/arxiv_2012_09388/ProofSystem.lean`** — Explicit proof terms (`Proof`), typing
  judgment (`ProofOf`), and provability (`Provable`) for all 10 axioms and 7 rules of Section 3.3
  and Appendix A (Table 1); the Section 3.3 example `id_provable`; the minimal 7-axiom, 2-rule
  subsystem (`ProvableNecessary`) and equivalence `provable_iff_necessary`; derivation of positive
  introspection (`provable_ax4`) and axiom B (`provable_axB`); and soundness (`proofOf_sound`,
  `soundness_model`, `soundness`, `not_provable_perp`).
- **`Papers/arxiv_2012_09388/Completeness.lean`** — Consistent and maximal consistent sets
  (`Decider`, `ConsistentSet`, `ConsistentDecider`, `DeciderWorld`, `decides`), both the paper's
  explicit enumerated Lindenbaum chain extension (`dcomplete_extension_lindenbaum`) and the
  uncountable Zorn extension (`dcomplete_extension`), the canonical Henkin S5 model (`access`,
  `access_equivalence`, `henkinWorlds`), the modal existence lemma (`neighborhood`), the Truth
  Lemma (`henkin_correctness`), **Theorem 2** (`completeness`, plus `completeness_univ`), combined
  soundness and completeness (`tautology_iff_provable`, `tautology_iff_provableNecessary`), and
  full PAL·S5 soundness and completeness (`tautology_iff_provable_reduce`,
  `valid_all_universes_of_tautology`).
- **`Papers/arxiv_2012_09388/Witnesses.lean`** — Intended-domain two-agent Muddy Children S5
  model witness (`muddyModel`, `muddy_announcement_knowledge_gain`), non-triviality of provability
  (`not_provable_atomProp_muddy`), non-degeneracy of the Henkin model
  (`exists_two_distinct_deciderWorlds`), concrete Lindenbaum extension witness
  (`lindenbaum_extension_witness`), and the semantic soundness-and-completeness bridge to upstream
  `Cslib.Logic.Modal.Unimodal.S5` (`provable_iff_mem_cslib_S5`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2012_09388.*`) |
| :--- | :--- |
| Section 3.1: `sentence`, connectives (`L208–216`) | `Sentence`, `Sentence.neg`, `Sentence.diamond`, `Sentence.and`, `Sentence.or`, `Sentence.iff`, `Sentence.verum`, `Sentence.bigAnd` |
| Section 3.2: `worlds`, `evaluate`, `M\|_P`, `⊨`, `≡` (`L223–240`) | `Worlds`, `Worlds.restrict`, `Worlds.restrictSubtype`, `evaluate`, `evaluate_restrict_iff_restrictSubtype`, `Tautology`, `LogEquiv` |
| Section 3.3 & Appendix A Table 1: `proof`, `proof_of`, `provable` (`L248–250`, `L454–476`) | `Proof`, `ProofOf`, `Provable`, `ProvableNecessary`, `provable_iff_necessary` |
| Section 3.3: `id_provable` (`L255–262`) | `id_provable` |
| Section 4: `static` (`L270`) | `Sentence.Static` |
| Section 4, Eq. (1): reduction axioms (`L279–284`, `L292–293`) | `recursion_atomProp`, `recursion_perp`, `recursion_imply`, `recursion_box`, `recursion_box_alt` |
| Section 4.2: `reduction_lemma` (`L306–307`) | `reduction_lemma`, `reduceAnnounce`, `reduce` |
| Theorem 1 (Recursion Theorem, Sections 1 & 4, `L89–91`, `L273–274`): `reduction_dynamics` | `reduction_dynamics`, `reduction_dynamics_univ` |
| Section 5.1: `decider`, `consistent_set`, `consistent_decider`, `decider_world`, `decides` (`L330–337`) | `Decider`, `ConsistentSet`, `ConsistentDecider`, `DeciderWorld`, `decides` |
| Section 5.2: `dcomplete_extension` (`L344–354`) | `lindenbaumStep`, `lindenbaumChain`, `dcomplete_extension_lindenbaum`, `dcomplete_extension` |
| Section 5.3: `access`, `henkin_worlds` (`L360–371`) | `access`, `access_equivalence`, `henkinWorlds` |
| Section 5.4: `neighborhood`, `henkin_correctness` (`L378–390`) | `neighborhood`, `henkin_correctness` |
| Theorem 2 (Completeness Theorem, Sections 1 & 5.5, `L92–94`, `L397–398`): `completeness` | `completeness`, `completeness_univ`, `satisfiable_of_consistentSet`, `tautology_iff_provable`, `tautology_iff_provable_reduce` |
| Section 5 & Appendix A: soundness (`L315`, `L450–482`) | `proofOf_sound`, `soundness_model`, `soundness`, `not_provable_perp` |

## Design Notes

- **Universe polymorphism and generality:** `Sentence α agent` and `Worlds α agent W` are
  universe-polymorphic (`α : Type u`, `agent : Type v`, `W : Type w`). Alongside the paper's
  explicit enumerated Lindenbaum construction (`dcomplete_extension_lindenbaum` assuming
  `[Encodable (Sentence α agent)]`, supported by `instEncodableSentence`), we prove the
  uncountable maximal-consistent-set extension (`dcomplete_extension`) via Zorn's lemma, so
  `henkin_correctness` and `completeness` hold without any encodability hypothesis.
- **Faithful Table 1 proof system:** `Proof` and `ProofOf` implement all 10 axioms and 7 rules
  verbatim from Appendix A Table 1, including `Trans` as printed (`□_i □_i φ → □_i φ`, which is
  sound as an instance of `Ref`). Positive introspection (`□_i φ → □_i □_i φ`, `provable_ax4`)
  and all redundant axioms and rules are formally derived from the necessary axioms `S1`–`S3`,
  `Distr`, `Ref`, `Sym` and rules `MP`, `Truth` (`provable_iff_necessary`), so the literal Table 1
  system is both sound and complete for S5.
- **Upstream `Cslib` connection:** For the unimodal static fragment (`agent = Unit`),
  `Papers.arxiv_2012_09388.provable_iff_mem_cslib_S5` bridges provability directly to
  `Cslib.Logic.Modal.Unimodal.S5`.
