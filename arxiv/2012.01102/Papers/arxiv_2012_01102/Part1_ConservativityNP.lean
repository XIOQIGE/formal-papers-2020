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

public import Papers.arxiv_2012_01102.Part1_Analyticity
public import Papers.arxiv_2012_01102.Part1_CutElimination
public import Papers.arxiv_2012_01102.Part1_MLLHardnessPoly
public import Papers.arxiv_2012_01102.Part1_GSInNP
public import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.CountingComplexity.Basic
import PaperLib.Computability.CountingComplexity.ParsimoniousCookLevin
import PaperLib.Computability.CountingComplexity.ParsimoniousSAT
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Section 8 Corollaries: Conservativity over `MLL-` and NP-Completeness of `GS`

Assembles the remaining headline results of Sections 5 and 8 of Acclavio–Horne–Straßburger
(`arXiv:2012.01102`):
- `cor_MLL` (`cor:MLL`, L4105): for every unit-free formula `φ`,
  `MLLProves {φ} ↔ Proves GS φ.toGraph`.
- `obs_cook_reckhow` (`obs:cook-reckhow`, L2071): `GS` admits a polynomial-time sound and
  polynomially-complete binary proof verifier (`verifyGSProofBits`).
- `polyTimeManyOneReducible_mll_GS` and `gsProves_isNPHard`: polynomial-time many-one reduction
  from unit-free `MLL-` provability to `GS` provability and NP-hardness of `GS`.
- `cor_NP` (`cor:NP`, L4126): provability in `GS` is NP-complete under the canonical faithful
  binary graph encoding `encodeGraph`.
-/

namespace Papers.arxiv_2012_01102

open Computability

public section

/-- Corollary `cor:MLL` (L4105): for any unit-free formula `φ`, `φ` is provable in the sequent
calculus `MLL-` iff its cograph `⟦φ⟧` is provable in `GS`. -/
public theorem cor_MLL (φ : MLLFormula) :
    MLLProves {φ} ↔ Proves GS φ.toGraph :=
  (mllProves_iff_aidr_swir φ).trans <|
    (thm_conservativity (LinearLogic.CographFormula.toGraph_isCograph φ.toFormula)).symm.trans
      (proves_GSplus_iff φ.toGraph)

/-- Non-vacuity witness for `cor_MLL`: `a ⅋ a⊥` is provable in both `MLL-` and `GS`. -/
public theorem cor_MLL_witness :
    let φ : MLLFormula := .par (.atom (.pos 0)) (.atom (.neg 0))
    MLLProves {φ} ∧ Proves GS φ.toGraph := by
  intro φ
  have hmll : MLLProves {φ} := MLLProves.par (MLLProves.ax (.pos 0))
  exact ⟨hmll, (cor_MLL φ).mp hmll⟩

/-- Observation `obs:cook-reckhow` (L2071): `GS` forms a Cook–Reckhow propositional proof system
with a polynomial-time computable binary proof verifier `verifyGSProofBits` that is sound and
polynomially boundedly complete for `Proves GS`. -/
public theorem obs_cook_reckhow :
    ComputableInPolyTime
      (encodeProdList encodeGraph (id : List Bool → List Bool))
      encodeBool
      verifyGSProofBits ∧
    (∀ G w, verifyGSProofBits (G, w) = true → Proves GS G) ∧
    (∀ G, Proves GS G →
      ∃ w : List Bool, w.length ≤ gsWitnessBoundPoly.eval (encodeGraph G).length ∧
        verifyGSProofBits (G, w) = true) := by
  refine ⟨computableInPolyTime_verifyGSProofBits, ?_, ?_⟩
  · intro G w hw
    rw [verifyGSProofBits_def] at hw
    exact verifyGSProof_sound G (decodeBinaryNatList w) hw
  · intro G hP
    obtain ⟨wList, hv, hlen⟩ := verifyGSProof_complete G hP
    refine ⟨encodeBinaryNatList wList, hlen, ?_⟩
    rw [verifyGSProofBits_def, decodeBinaryNatList_encodeBinaryNatList]
    exact hv

/-- Unit-free `MLL-` provability reduces in polynomial time to `GS` provability via
`MLLFormula.toGraph`. -/
public theorem polyTimeManyOneReducible_mll_GS :
    PolyTimeManyOneReducible encodeMLLFormula encodeGraph
      {φ : MLLFormula | MLLProves {φ}}
      {G : Graph | Proves GS G} :=
  polyTimeManyOneReducible_iff.mpr
    ⟨MLLFormula.toGraph, computableInPolyTime_mllToGraph, fun φ ↦ cor_MLL φ⟩

/-- NP-hardness half of Corollary `cor:NP` (L4126): provability in `GS` is NP-hard under the
canonical faithful binary graph encoding `encodeGraph`. -/
public theorem gsProves_isNPHard :
    IsNPHard encodeGraph {G : Graph | Proves GS G} := by
  rw [isNPHard_iff]
  intro L' hL'
  obtain ⟨f, hfSharp, hfPos⟩ := inNP_iff_exists_inSharpP_pos.mp hL'
  obtain ⟨r₁, hr₁Poly, hr₁Eq⟩ :=
    parsimoniousReducible_iff.mp (inSharpP_parsimoniousReducible_circuitSAT hfSharp)
  have h1 : PolyTimeManyOneReducible encodeGraph encodeOneInThreeSAT L'
      {Ψ : OneInThreeSATInstance | 0 < countOneInThreeSAT Ψ} := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨circuitSATToOneInThreeSAT ∘ r₁, hr₁Poly.comp computableInPolyTime_circuitSATToOneInThreeSAT,
        fun G ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Function.comp_apply,
      countOneInThreeSAT_circuitSATToOneInThreeSAT, ← hr₁Eq G]
    exact hfPos G
  exact (h1.trans polyTimeManyOneReducible_oneInThree_mll).trans polyTimeManyOneReducible_mll_GS

/-- Corollary `cor:NP` (L4126): provability in the graphical proof system `GS` is NP-complete
under the canonical faithful binary graph encoding `encodeGraph`. -/
public theorem cor_NP :
    IsNPComplete encodeGraph {G : Graph | Proves GS G} :=
  isNPComplete_iff.mpr ⟨gsProves_inNP, gsProves_isNPHard⟩

end

end Papers.arxiv_2012_01102
