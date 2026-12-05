module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.StandardModelCentralizers
public import Papers.arxiv_2012_03933.StarDecompositions

import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum

/-!
# Standard Model Gauge Bosons, Colour Star-Decomposition, and Fermion Nomenclature in `e₇`

Formalizes the weak isospin, colour, hypercharge, fermion quantum-number table, antiparticle
pairing, and right-handed neutrino characterization from Section 6 of Benjamin Nasmith's
*An Exceptional Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933v1`).

## Main declarations

- `Papers.«arxiv-2012.03933».wPlusRoot`, `Papers.«arxiv-2012.03933».wMinusRoot`,
  `Papers.«arxiv-2012.03933».w0_eq_one_iff`, `Papers.«arxiv-2012.03933».w0_eq_neg_one_iff`,
  `Papers.«arxiv-2012.03933».isospin_spectrum_cards`,
  `Papers.«arxiv-2012.03933».sl2InSm_eq_span_w0_wpm`: weak isospin `5`-grading counts (`60`
  right-handed, `32 + 32` left-handed, `1 + 1` `W±` bosons) and `span(W₀, W⁺, W⁻) = sl₂`.
- `Papers.«arxiv-2012.03933».gluonRootSet`, `Papers.«arxiv-2012.03933».ColorSector`,
  `Papers.«arxiv-2012.03933».mem_gluonRootSet_iff_eigenvalues`,
  `Papers.«arxiv-2012.03933».sl3ColorInSm_eq_span_gluons`,
  `Papers.«arxiv-2012.03933».color_partition_and_cards`,
  `Papers.«arxiv-2012.03933».gluon_starDecomp_eq_colorLines`: the six coloured gluon roots,
  `span(λ₃, λ₈, gluons) = sl₃`, the `6 + 6 × 15 + 30 = 126` colour partition, and its exact
  realization as the `starDecompA/B/C/D` star-decomposition of `rootLineSystem .E7`.
- `Papers.«arxiv-2012.03933».hypercharge_five_thirds_iff`: `B = ±5/3` occurs exclusively on the
  `12` roots of `A₄ \ (A₁ × A₂)`.
- `Papers.«arxiv-2012.03933».FermionSpecies`, `Papers.«arxiv-2012.03933».smQuantumNumbers`,
  `Papers.«arxiv-2012.03933».fermionQuantumNumbers`,
  `Papers.«arxiv-2012.03933».figure4QuantumNumbers_injective`,
  `Papers.«arxiv-2012.03933».smQuantumNumbers_e7ReflSelf`,
  `Papers.«arxiv-2012.03933».e7_sdiff_a4_quantumNumbers_classification`: fermion quantum-number
  table, antiparticle eigenvalue negation and projective-line pairing, and classification of all
  `106` roots in `E₇ \ A₄`.
- `Papers.«arxiv-2012.03933».nuR_roots_iff_orth_a4`,
  `Papers.«arxiv-2012.03933».nuR_roots_iff_null_quantumNumbers`: characterization of the six
  right-handed neutrino roots as the unique roots in `E₇` perpendicular to `A₄` and the unique
  roots with `(B, W₀, λ₃, √3 λ₈) = (0, 0, 0, 0)`.

## Source correspondence

- `main.tex` (`arXiv:2012.03933v1`), Section 6 (lines 460–545),
  `\label{particlenomenclature}` (Figure 4), and Remark 6.1.

## Formalization notes

None (Figure 4 lists `ν_R` alongside the `15` charged/chiral species for `16` rows total; Section 7
line 614 explicitly notes `"fifteen (or sixteen) particles"` depending on whether the generationless
centralizer `ν_R` states are counted alongside each `15`-species generation).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace Matrix
open Projectivization (mk)
open LieAlgebra TauCeti.DynkinType

section E7RootLineHelpers

lemma div_six_eq_iff {x m : ℤ} {q : ℚ} (hq : (m : ℚ) / 6 = q) :
    (x : ℚ) / 6 = q ↔ x = m := by
  rw [← hq, div_eq_div_iff (by norm_num) (by norm_num), mul_eq_mul_right_iff]
  exact ⟨fun h ↦ Int.cast_injective (α := ℚ) (h.resolve_right (by norm_num)),
    fun h ↦ .inl (congrArg Int.cast h)⟩

/-- Bounded-depth equivalence `Fin 14 × Fin 9 ≃ Fin 126` avoiding `Fin.succ^125` recursion. -/
@[expose] def fin14x9Equiv : Fin 14 × Fin 9 ≃ Fin 126 where
  toFun p := ⟨9 * p.1.1 + p.2.1, by omega⟩
  invFun γ := (⟨γ.1 / 9, by omega⟩, ⟨γ.1 % 9, by omega⟩)
  left_inv p := by
    ext <;> dsimp
    · omega
    · omega
  right_inv γ := Fin.ext (Nat.div_add_mod γ.1 9)

lemma card_filter_fin126_eq_sum (p : Fin 126 → Bool) :
    (Finset.univ.filter fun γ : Fin 126 ↦ p γ = true).card =
      ∑ a : Fin 14, ∑ b : Fin 9, if p (fin14x9Equiv (a, b)) = true then 1 else 0 := by
  rw [Finset.card_filter,
    ← Equiv.sum_comp fin14x9Equiv (fun γ : Fin 126 ↦ if p γ = true then 1 else 0),
    Fintype.sum_prod_type]

/-- Closed-form sparse evaluation of `e7RootVec γ` without matrix or `Finset.sum` overhead. -/
@[expose] def fastRootVec (γ : Fin 126) : Fin 7 → ℤ
  | 0 => 2 * e7CorootVec γ 0 - e7CorootVec γ 2
  | 1 => 2 * e7CorootVec γ 1 - e7CorootVec γ 3
  | 2 => -e7CorootVec γ 0 + 2 * e7CorootVec γ 2 - e7CorootVec γ 3
  | 3 => -e7CorootVec γ 1 - e7CorootVec γ 2 + 2 * e7CorootVec γ 3 - e7CorootVec γ 4
  | 4 => -e7CorootVec γ 3 + 2 * e7CorootVec γ 4 - e7CorootVec γ 5
  | 5 => -e7CorootVec γ 4 + 2 * e7CorootVec γ 5 - e7CorootVec γ 6
  | 6 => -e7CorootVec γ 5 + 2 * e7CorootVec γ 6

theorem e7RootVec_eq_fastRootVec (γ : Fin 126) (r : Fin 7) :
    e7RootVec γ r = fastRootVec γ r := by
  revert γ r; exact forall_fin126 (by decide)

/-- Closed-form sparse evaluation of `rootWeightSix i γ` without `Finset.sum`. -/
@[expose] def fastWeightSix (i : Fin 7) (γ : Fin 126) : ℤ :=
  match i with
  | 0 => 6 * e7CorootVec γ 1 - 3 * e7CorootVec γ 3
  | 1 => 12 * e7CorootVec γ 0 - 6 * e7CorootVec γ 2
  | 2 => 18 * e7CorootVec γ 2 - 12 * e7CorootVec γ 3
  | 3 => 10 * e7CorootVec γ 3 - 12 * e7CorootVec γ 4
  | 4 => -6 * e7CorootVec γ 4 + 12 * e7CorootVec γ 5 - 6 * e7CorootVec γ 6
  | 5 => -6 * e7CorootVec γ 4 + 18 * e7CorootVec γ 6
  | 6 => 2 * e7CorootVec γ 4

theorem rootWeightSix_eq_fastWeightSix (i : Fin 7) (γ : Fin 126) :
    rootWeightSix i γ = fastWeightSix i γ :=
  forall_fin126 (P := fun x ↦ ∀ k : Fin 7, rootWeightSix k x = fastWeightSix k x) (by decide) γ i

/-- Computable opposite-root involution `γ ↦ -γ` on `Fin 126`. -/
@[expose] def e7OppIdx (γ : Fin 126) : Fin 126 :=
  if h : (γ : ℕ) < 63 then ⟨(γ : ℕ) + 63, by omega⟩ else ⟨(γ : ℕ) - 63, by omega⟩

theorem e7ReflSelf_eq_e7OppIdx (γ : Fin 126) : e7ReflSelf γ = e7OppIdx γ := by
  have hopp_root : ∀ (x : Fin 126) (j : Fin 7), e7RootVec (e7OppIdx x) j = -e7RootVec x j :=
    forall_fin126 (by decide)
  apply e7Root.injective
  ext j
  rw [e7Root_e7ReflSelf, Pi.neg_apply, ← e7RootVec_eq, ← e7RootVec_eq, hopp_root γ j]

@[simp] theorem e7ReflSelf_involutive (γ : Fin 126) : e7ReflSelf (e7ReflSelf γ) = γ := by
  have hopp_inv : ∀ x : Fin 126, e7OppIdx (e7OppIdx x) = x := forall_fin126 (by decide)
  rw [e7ReflSelf_eq_e7OppIdx, e7ReflSelf_eq_e7OppIdx, hopp_inv]

/-- Computable Cartan pairing `⟨α, β^∨⟩ = ∑ j, e7RootVec α j * e7CorootVec β j` on `E₇` roots. -/
@[expose] def e7RootPairing (α β : Fin 126) : ℤ :=
  ∑ j : Fin 7, e7RootVec α j * e7CorootVec β j

/-- Closed-form sparse evaluation of `e7RootPairing α β` without `Finset.sum`. -/
@[expose] def fastRootPairing (α β : Fin 126) : ℤ :=
  fastRootVec α 0 * e7CorootVec β 0 + fastRootVec α 1 * e7CorootVec β 1 +
    fastRootVec α 2 * e7CorootVec β 2 + fastRootVec α 3 * e7CorootVec β 3 +
    fastRootVec α 4 * e7CorootVec β 4 + fastRootVec α 5 * e7CorootVec β 5 +
    fastRootVec α 6 * e7CorootVec β 6

theorem e7RootPairing_eq_fastRootPairing (α β : Fin 126) :
    e7RootPairing α β = fastRootPairing α β := by
  simp only [e7RootPairing, Fin.sum_univ_seven, e7RootVec_eq_fastRootVec, fastRootPairing]

theorem e7_datum_pairing_eq (α β : Fin 126) :
    (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).pairing
      (finCongr numRoots_E7.symm α) (finCongr numRoots_E7.symm β) = e7RootPairing α β := by
  simp only [simplyConnectedRootDatum_E7]
  change e7SimplyConnectedRootDatum.pairing α β = e7RootPairing α β
  rw [e7SimplyConnectedRootDatum_pairing]
  simp only [dotProduct, e7RootPairing, e7RootVec_eq, e7CorootVec_eq]

/-- Projective line in `rootLineSystem .E7` spanned by root `γ : Fin 126`. -/
noncomputable def e7ProjectiveLine (γ : Fin 126) :
    ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank)) :=
  rootLine .E7 isSimplyLaced_E7 valid_E7 (finCongr numRoots_E7.symm γ)

theorem e7ProjectiveLine_def (γ : Fin 126) :
    e7ProjectiveLine γ = rootLine .E7 isSimplyLaced_E7 valid_E7 (finCongr numRoots_E7.symm γ) := by
  unfold e7ProjectiveLine; rfl

lemma finCongr_e7ReflSelf (γ : Fin 126) :
    finCongr numRoots_E7.symm (e7ReflSelf γ) =
      (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm
        (finCongr numRoots_E7.symm γ) (finCongr numRoots_E7.symm γ) := by
  apply (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root.injective
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
    simplyConnectedRootDatum_E7_root, simplyConnectedRootDatum_E7_root]
  have h1 : e7Root (finCongr numRoots_E7.symm (e7ReflSelf γ)) = e7Root (e7ReflSelf γ) :=
    congrArg e7Root (Fin.ext rfl)
  have h2 : e7Root (finCongr numRoots_E7.symm γ) = e7Root γ := congrArg e7Root (Fin.ext rfl)
  rw [h1, h2]
  exact e7Root_e7ReflSelf γ

@[simp] theorem e7ProjectiveLine_e7ReflSelf (γ : Fin 126) :
    e7ProjectiveLine (e7ReflSelf γ) = e7ProjectiveLine γ := by
  rw [e7ProjectiveLine_def, e7ProjectiveLine_def, finCongr_e7ReflSelf,
    rootLine_reflectionPerm_self]

theorem e7ProjectiveLine_eq_iff (α β : Fin 126) :
    e7ProjectiveLine α = e7ProjectiveLine β ↔ α = β ∨ α = e7ReflSelf β := by
  rw [e7ProjectiveLine_def, e7ProjectiveLine_def, rootLine_apply, rootLine_apply,
    rootLineSystem_mk_eq_iff, ← finCongr_e7ReflSelf]
  exact or_congr (finCongr numRoots_E7.symm).injective.eq_iff
    (finCongr numRoots_E7.symm).injective.eq_iff

theorem lineOrthogonal_e7ProjectiveLine_iff (α β : Fin 126) :
    LineOrthogonal (e7ProjectiveLine α) (e7ProjectiveLine β) ↔ e7RootPairing α β = 0 := by
  rw [lineOrthogonal_iff, e7ProjectiveLine_def, e7ProjectiveLine_def, lineCosine_rootLine,
    e7_datum_pairing_eq, div_eq_zero_iff]
  simp only [abs_eq_zero, Int.cast_eq_zero, OfNat.ofNat_ne_zero, or_false]

/-- Image in `rootLineSystem .E7` of a `Finset (Fin 126)` of `E₇` root indices. -/
noncomputable def e7LineSet (S : Finset (Fin 126)) :
    Finset (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank)))
  S.image e7ProjectiveLine

theorem mem_e7LineSet_iff (S : Finset (Fin 126))
    (l : ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank))) :
    l ∈ e7LineSet S ↔ ∃ γ ∈ S, e7ProjectiveLine γ = l := by
  classical
  unfold e7LineSet
  exact Finset.mem_image

lemma isStar_e7ProjectiveLine_triple {α β δ : Fin 126}
    (hsum : e7CorootVec α + e7CorootVec β + e7CorootVec δ = 0) :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank)))
    IsStar {e7ProjectiveLine α, e7ProjectiveLine β, e7ProjectiveLine δ} := by
  classical
  let f := finCongr numRoots_E7.symm
  let c (x : Fin 126) : Fin TauCeti.DynkinType.E7.rank → ℝ :=
    fun j ↦ ((TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot (f x) j : ℝ)
  have hc_sum : c α + c β + c δ = 0 := by
    ext j
    have hj := congrFun hsum j
    simp only [e7CorootVec_eq] at hj
    have hcor (x : Fin 126) :
        (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot (f x) j =
          e7Coroot x j := by
      rw [simplyConnectedRootDatum_E7_coroot]
      exact congrFun (congrArg e7Coroot (Fin.ext rfl)) j
    simp only [c, Pi.add_apply, Pi.zero_apply, hcor]
    exact_mod_cast hj
  have hv_sum : rootVec .E7 isSimplyLaced_E7 valid_E7 (f α) +
      rootVec .E7 isSimplyLaced_E7 valid_E7 (f β) +
      rootVec .E7 isSimplyLaced_E7 valid_E7 (f δ) = 0 := by
    simp only [rootVec_apply]
    change rootEuclideanMap .E7 isSimplyLaced_E7 (c α) +
      rootEuclideanMap .E7 isSimplyLaced_E7 (c β) +
      rootEuclideanMap .E7 isSimplyLaced_E7 (c δ) = 0
    rw [← map_add, ← map_add, hc_sum, map_zero]
  simpa only [e7ProjectiveLine_def, rootLine_apply] using
    isStar_of_sq2_sum_zero (norm_sq_rootVec .E7 _ _ (f α)) (norm_sq_rootVec .E7 _ _ (f β))
      (norm_sq_rootVec .E7 _ _ (f δ)) hv_sum

end E7RootLineHelpers

section IsospinAndSl2

/-- Root index of the `W⁺` weak boson (`α₁`, Bourbaki node `2`). -/
@[expose] def wPlusRoot : Fin 126 := 1

/-- Root index of the `W⁻` weak boson (`-α₁`). -/
@[expose] def wMinusRoot : Fin 126 := 64

@[simp] theorem e7ReflSelf_wPlusRoot : e7ReflSelf wPlusRoot = wMinusRoot := by
  rw [e7ReflSelf_eq_e7OppIdx]; rfl

@[simp] theorem e7ReflSelf_wMinusRoot : e7ReflSelf wMinusRoot = wPlusRoot := by
  rw [e7ReflSelf_eq_e7OppIdx]; rfl

/-- `wPlusRoot` is the unique root in `E₇` with weak isospin eigenvalue `W₀ = 1`. -/
theorem w0_eq_one_iff (γ : Fin 126) :
    rootWeight w0VecRat γ = 1 ↔ γ = wPlusRoot := by
  rw [w0VecRat_def, rootWeight_smOpVecRat, div_six_eq_iff (m := 6) (by norm_num),
    rootWeightSix_eq_fastWeightSix]
  revert γ; exact forall_fin126 (by decide)

/-- `wMinusRoot` is the unique root in `E₇` with weak isospin eigenvalue `W₀ = -1`. -/
theorem w0_eq_neg_one_iff (γ : Fin 126) :
    rootWeight w0VecRat γ = -1 ↔ γ = wMinusRoot := by
  rw [w0VecRat_def, rootWeight_smOpVecRat, div_six_eq_iff (m := -6) (by norm_num),
    rootWeightSix_eq_fastWeightSix]
  revert γ; exact forall_fin126 (by decide)

/-- Exact multiplicity distribution of the weak isospin `5`-grading on the `126` roots of `E₇`:
`60` right-handed (`W₀ = 0`), `32 + 32` left-handed (`W₀ = ±1/2`), and `1 + 1` `W±` (`W₀ = ±1`). -/
theorem isospin_spectrum_cards :
    (Finset.univ.filter fun γ : Fin 126 ↦ rootWeight w0VecRat γ = 0).card = 60 ∧
      (Finset.univ.filter fun γ : Fin 126 ↦ rootWeight w0VecRat γ = 1 / 2).card = 32 ∧
      (Finset.univ.filter fun γ : Fin 126 ↦ rootWeight w0VecRat γ = -(1 / 2)).card = 32 ∧
      (Finset.univ.filter fun γ : Fin 126 ↦ rootWeight w0VecRat γ = 1).card = 1 ∧
      (Finset.univ.filter fun γ : Fin 126 ↦ rootWeight w0VecRat γ = -1).card = 1 := by
  have hconv (m : ℤ) (q : ℚ) (hq : (m : ℚ) / 6 = q) :
      (Finset.univ.filter fun γ : Fin 126 ↦ rootWeight w0VecRat γ = q) =
        Finset.univ.filter fun γ : Fin 126 ↦ decide (fastWeightSix 0 γ = m) = true := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      w0VecRat_def, rootWeight_smOpVecRat, div_six_eq_iff hq, rootWeightSix_eq_fastWeightSix]
  rw [hconv 0 0 (by norm_num), hconv 3 (1 / 2) (by norm_num), hconv (-3) (-(1 / 2)) (by norm_num),
    hconv 6 1 (by norm_num), hconv (-6) (-1) (by norm_num)]
  simp only [card_filter_fin126_eq_sum]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- `W₀`, `e_{W⁺}`, and `e_{W⁻}` span the weak `sl₂` component `sl2InSm` of `g_SM`. -/
theorem sl2InSm_eq_span_w0_wpm :
    (sl2InSm : Submodule ℂ (simpleLieAlgebra .E7 valid_E7)) =
      Submodule.span ℂ {opW0, e7E wPlusRoot, e7E wMinusRoot} := by
  have hroots : e7SubRoots sl2RootSet = {wPlusRoot, wMinusRoot} := by
    ext γ; simp only [Finset.mem_insert, Finset.mem_singleton]
    revert γ; exact forall_fin126 (by decide)
  have hw0_eq : opW0 = (1 / 2 : ℂ) • e7H 1 := by
    rw [opW0_def, cartanElement_def, Fin.sum_univ_seven]
    simp only [w0VecRat_def, smOpVecRat_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hh1_eq : e7H 1 = (2 : ℂ) • opW0 := by rw [hw0_eq, smul_smul]; norm_num
  have hsub : (sl2InSm : Submodule ℂ (simpleLieAlgebra .E7 valid_E7)) =
      Submodule.span ℂ (e7SpanGen sl2RootSet sl2RootSet) := by
    ext x; exact (sl2InSm_def ▸ mem_e7SpanSubalgebra_iff _ _ _ x)
  rw [hsub]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (⟨j, hj, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · have hj1 : j = 1 := by revert j hj; decide
      subst hj1; rw [hh1_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hroots] at hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact Submodule.subset_span (by simp)
      · rw [Finset.mem_singleton.mp hγ]; exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | h)
    · rw [hw0_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨1, by decide, rfl⟩))
    · exact Submodule.subset_span (.inr ⟨wPlusRoot, by rw [hroots]; simp, rfl⟩)
    · rw [Set.mem_singleton_iff.mp h]
      exact Submodule.subset_span (.inr ⟨wMinusRoot, by rw [hroots]; simp, rfl⟩)

end IsospinAndSl2

section ColourAndGluons

/-- The six root indices of the coloured gluons (`A₂` on Bourbaki nodes `{0, 2}`). -/
@[expose] def gluonRootSet : Finset (Fin 126) := {0, 2, 12, 63, 65, 75}

/-- `e7SubRoots sl3ColorRootSet` consists of the six roots in `gluonRootSet`. -/
theorem e7SubRoots_sl3ColorRootSet_eq : e7SubRoots sl3ColorRootSet = gluonRootSet := by
  ext γ; simp only [gluonRootSet, Finset.mem_insert, Finset.mem_singleton]
  revert γ; exact forall_fin126 (by decide)

/-- The six gluon roots are characterized by `(λ₃, √3 λ₈)` eigenvalues `±(2, 0)`, `±(-1, 3)`, and
`±(-1, -3)`. -/
theorem mem_gluonRootSet_iff_eigenvalues (γ : Fin 126) :
    γ ∈ gluonRootSet ↔
      (rootWeight lambda3VecRat γ, rootWeight sqrt3Lambda8VecRat γ) ∈
        ({(2, 0), (-2, 0), (-1, 3), (1, -3), (-1, -3), (1, 3)} : Finset (ℚ × ℚ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, lambda3VecRat_def,
    sqrt3Lambda8VecRat_def, rootWeight_smOpVecRat,
    div_six_eq_iff (m := 12) (q := 2) (by norm_num),
    div_six_eq_iff (m := 0) (q := 0) (by norm_num),
    div_six_eq_iff (m := -12) (q := -2) (by norm_num),
    div_six_eq_iff (m := -6) (q := -1) (by norm_num),
    div_six_eq_iff (m := 18) (q := 3) (by norm_num),
    div_six_eq_iff (m := 6) (q := 1) (by norm_num),
    div_six_eq_iff (m := -18) (q := -3) (by norm_num),
    rootWeightSix_eq_fastWeightSix, gluonRootSet]
  revert γ; exact forall_fin126 (by decide)

/-- `λ₃`, `λ₈`, and the six gluon root vectors span `sl3ColorInSm` (`8` gluons). -/
theorem sl3ColorInSm_eq_span_gluons :
    (sl3ColorInSm : Submodule ℂ (simpleLieAlgebra .E7 valid_E7)) =
      Submodule.span ℂ ({opLambda3, opLambda8} ∪ (e7E '' (gluonRootSet : Set (Fin 126)))) := by
  have hl3 : opLambda3 = e7H 0 := by
    rw [opLambda3_def, cartanElement_def, Fin.sum_univ_seven]
    simp only [lambda3VecRat_def, smOpVecRat_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hsl8 : opSqrt3Lambda8 = e7H 0 + (2 : ℂ) • e7H 2 := by
    rw [opSqrt3Lambda8_def, cartanElement_def, Fin.sum_univ_seven]
    simp only [sqrt3Lambda8VecRat_def, smOpVecRat_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hl8_inv : opSqrt3Lambda8 = (Real.sqrt 3 : ℂ) • opLambda8 := by
    rw [opLambda8_def, smul_smul, mul_inv_cancel₀ hs3_ne, one_smul]
  have hh2 : e7H 2 = (1 / 2 : ℂ) • ((Real.sqrt 3 : ℂ) • opLambda8 - opLambda3) := by
    rw [← hl8_inv, hsl8, hl3]; module
  have hsub : (sl3ColorInSm : Submodule ℂ (simpleLieAlgebra .E7 valid_E7)) =
      Submodule.span ℂ (e7SpanGen sl3ColorRootSet sl3ColorRootSet) := by
    ext x; exact (sl3ColorInSm_def ▸ mem_e7SpanSubalgebra_iff _ _ _ x)
  rw [hsub]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (⟨j, hj, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · have hj02 : j = 0 ∨ j = 2 := by revert j hj; decide
      rcases hj02 with rfl | rfl
      · rw [← hl3]; exact Submodule.subset_span (.inl (by simp))
      · rw [hh2]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (.inl (by simp))))
          (Submodule.subset_span (.inl (by simp))))
    · rw [e7SubRoots_sl3ColorRootSet_eq] at hγ
      exact Submodule.subset_span (.inr ⟨γ, hγ, rfl⟩)
  · rw [Submodule.span_le]
    rintro x ((rfl | h) | ⟨γ, hγ, rfl⟩)
    · rw [hl3]; exact Submodule.subset_span (.inl ⟨0, by decide, rfl⟩)
    · rw [Set.mem_singleton_iff.mp h, opLambda8_def, hsl8]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span (.inl ⟨0, by decide, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨2, by decide, rfl⟩))))
    · rw [← e7SubRoots_sl3ColorRootSet_eq] at hγ
      exact Submodule.subset_span (.inr ⟨γ, hγ, rfl⟩)

/-- The seven non-gluon colour sectors of `E₇` root spaces. -/
inductive ColorSector : Type
  | blue | antiBlue | red | antiRed | green | antiGreen | colorless
  deriving DecidableEq, Repr

/-- Finite enumeration of `ColorSector`. -/
instance instFintypeColorSector : Fintype ColorSector where
  elems := {.blue, .antiBlue, .red, .antiRed, .green, .antiGreen, .colorless}
  complete c := by cases c <;> simp

/-- Partner anti-colour involution on `ColorSector`. -/
def ColorSector.opposite : ColorSector → ColorSector
  | .blue => .antiBlue
  | .antiBlue => .blue
  | .red => .antiRed
  | .antiRed => .red
  | .green => .antiGreen
  | .antiGreen => .green
  | .colorless => .colorless

/-- Defining `(λ₃, √3 λ₈)` eigenvalue pair for each `ColorSector`. -/
def colorEigenpair : ColorSector → ℚ × ℚ
  | .blue => (0, 2)
  | .antiBlue => (0, -2)
  | .red => (-1, -1)
  | .antiRed => (1, 1)
  | .green => (1, -1)
  | .antiGreen => (-1, 1)
  | .colorless => (0, 0)

private def colorEigenpairSix : ColorSector → ℤ × ℤ
  | .blue => (0, 12)
  | .antiBlue => (0, -12)
  | .red => (-6, -6)
  | .antiRed => (6, 6)
  | .green => (6, -6)
  | .antiGreen => (-6, 6)
  | .colorless => (0, 0)

/-- Root indices in `E₇` belonging to colour sector `c`. -/
def colorRoots (c : ColorSector) : Finset (Fin 126) :=
  Finset.univ.filter fun γ ↦
    (rootWeight lambda3VecRat γ, rootWeight sqrt3Lambda8VecRat γ) = colorEigenpair c

@[simp] theorem mem_colorRoots_iff (c : ColorSector) (γ : Fin 126) :
    γ ∈ colorRoots c ↔
      (rootWeight lambda3VecRat γ, rootWeight sqrt3Lambda8VecRat γ) = colorEigenpair c := by
  simp [colorRoots]

private lemma mem_colorRoots_iff_six (c : ColorSector) (γ : Fin 126) :
    γ ∈ colorRoots c ↔
      (rootWeightSix 1 γ, rootWeightSix 2 γ) = colorEigenpairSix c := by
  rw [mem_colorRoots_iff, lambda3VecRat_def, sqrt3Lambda8VecRat_def, rootWeight_smOpVecRat,
    rootWeight_smOpVecRat]
  cases c <;> simp only [colorEigenpair, colorEigenpairSix, Prod.mk.injEq] <;>
    exact and_congr (div_six_eq_iff (by norm_num)) (div_six_eq_iff (by norm_num))

/-- Opposite roots swap colour and anti-colour (`blue ↔ antiBlue`, `red ↔ antiRed`,
`green ↔ antiGreen`, `colorless ↔ colorless`). -/
theorem e7ReflSelf_mem_colorRoots_iff (c : ColorSector) (γ : Fin 126) :
    e7ReflSelf γ ∈ colorRoots c ↔ γ ∈ colorRoots c.opposite := by
  simp only [mem_colorRoots_iff, rootWeight_e7ReflSelf]
  cases c <;> simp [ColorSector.opposite, colorEigenpair, neg_eq_iff_eq_neg]

/-- Exact colour decomposition of the `126` roots of `E₇`: `6` gluons, `15` each of
`blue`, `antiBlue`, `red`, `antiRed`, `green`, `antiGreen`, and `30` `colorless` roots. -/
theorem color_partition_and_cards :
    gluonRootSet.card = 6 ∧
      (colorRoots .blue).card = 15 ∧ (colorRoots .antiBlue).card = 15 ∧
      (colorRoots .red).card = 15 ∧ (colorRoots .antiRed).card = 15 ∧
      (colorRoots .green).card = 15 ∧ (colorRoots .antiGreen).card = 15 ∧
      (colorRoots .colorless).card = 30 ∧
      (∀ γ : Fin 126, γ ∈ gluonRootSet ↔ ∀ c : ColorSector, γ ∉ colorRoots c) ∧
      (∀ c₁ c₂ : ColorSector, c₁ ≠ c₂ → Disjoint (colorRoots c₁) (colorRoots c₂)) := by
  have hcard (c : ColorSector) :
      (colorRoots c).card =
        ∑ a : Fin 14, ∑ b : Fin 9,
          if decide ((fastWeightSix 1 (fin14x9Equiv (a, b)),
              fastWeightSix 2 (fin14x9Equiv (a, b))) = colorEigenpairSix c) = true
          then 1 else 0 := by
    have hset : colorRoots c =
        Finset.univ.filter fun γ : Fin 126 ↦
          decide ((fastWeightSix 1 γ, fastWeightSix 2 γ) = colorEigenpairSix c) = true := by
      ext γ
      simp only [mem_colorRoots_iff_six, rootWeightSix_eq_fastWeightSix, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [hset, card_filter_fin126_eq_sum]
  have hinj_c : Function.Injective colorEigenpairSix := by
    intro a b hab; revert a b hab; decide
  refine ⟨by decide,
    (hcard .blue).trans (by decide), (hcard .antiBlue).trans (by decide),
    (hcard .red).trans (by decide), (hcard .antiRed).trans (by decide),
    (hcard .green).trans (by decide), (hcard .antiGreen).trans (by decide),
    (hcard .colorless).trans (by decide),
    fun γ ↦ ?_, fun c₁ c₂ hne ↦ Finset.disjoint_left.mpr fun γ h1 h2 ↦ hne ?_⟩
  · simp only [mem_colorRoots_iff_six, rootWeightSix_eq_fastWeightSix, gluonRootSet,
      Finset.mem_insert, Finset.mem_singleton]
    revert γ; exact forall_fin126 (by decide)
  · rw [mem_colorRoots_iff_six] at h1 h2
    exact hinj_c (h1.symm.trans h2)

/-- The `A₂` gluon star `{e7ProjectiveLine 0, e7ProjectiveLine 2, e7ProjectiveLine 12}` induces
the exact colour star-decomposition of `rootLineSystem .E7` into `15` blue/anti-blue lines, `15`
red/anti-red lines, `15` green/anti-green lines, and `15` colourless lines. -/
theorem gluon_starDecomp_eq_colorLines :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank)))
    let L := rootLineSystem .E7 isSimplyLaced_E7 valid_E7
    let l0 := e7ProjectiveLine 0
    let l2 := e7ProjectiveLine 2
    let l12 := e7ProjectiveLine 12
    IsStar {l0, l2, l12} ∧
      {l0, l2, l12} = e7LineSet gluonRootSet ∧
      starDecompA L l0 l2 l12 = e7LineSet (colorRoots .blue ∪ colorRoots .antiBlue) ∧
      starDecompB L l0 l2 l12 = e7LineSet (colorRoots .red ∪ colorRoots .antiRed) ∧
      starDecompC L l0 l2 l12 = e7LineSet (colorRoots .green ∪ colorRoots .antiGreen) ∧
      starDecompD L l0 l2 l12 = e7LineSet (colorRoots .colorless) := by
  have hcheckA : ∀ γ : Fin 126,
      (γ ≠ 0 ∧ γ ≠ 63 ∧ γ ≠ 2 ∧ γ ≠ 65 ∧ γ ≠ 12 ∧ γ ≠ 75 ∧
          e7RootPairing γ 0 = 0 ∧ e7RootPairing γ 2 ≠ 0 ∧ e7RootPairing γ 12 ≠ 0) ↔
        ((rootWeightSix 1 γ, rootWeightSix 2 γ) = (0, 12) ∨
          (rootWeightSix 1 γ, rootWeightSix 2 γ) = (0, -12)) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcheckB : ∀ γ : Fin 126,
      (γ ≠ 0 ∧ γ ≠ 63 ∧ γ ≠ 2 ∧ γ ≠ 65 ∧ γ ≠ 12 ∧ γ ≠ 75 ∧
          e7RootPairing γ 0 ≠ 0 ∧ e7RootPairing γ 2 = 0 ∧ e7RootPairing γ 12 ≠ 0) ↔
        ((rootWeightSix 1 γ, rootWeightSix 2 γ) = (-6, -6) ∨
          (rootWeightSix 1 γ, rootWeightSix 2 γ) = (6, 6)) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcheckC : ∀ γ : Fin 126,
      (γ ≠ 0 ∧ γ ≠ 63 ∧ γ ≠ 2 ∧ γ ≠ 65 ∧ γ ≠ 12 ∧ γ ≠ 75 ∧
          e7RootPairing γ 0 ≠ 0 ∧ e7RootPairing γ 2 ≠ 0 ∧ e7RootPairing γ 12 = 0) ↔
        ((rootWeightSix 1 γ, rootWeightSix 2 γ) = (6, -6) ∨
          (rootWeightSix 1 γ, rootWeightSix 2 γ) = (-6, 6)) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcheckD : ∀ γ : Fin 126,
      (γ ≠ 0 ∧ γ ≠ 63 ∧ γ ≠ 2 ∧ γ ≠ 65 ∧ γ ≠ 12 ∧ γ ≠ 75 ∧
          e7RootPairing γ 0 = 0 ∧ e7RootPairing γ 2 = 0 ∧ e7RootPairing γ 12 = 0) ↔
        (rootWeightSix 1 γ, rootWeightSix 2 γ) = (0, 0) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcor02_75 : e7CorootVec 0 + e7CorootVec 2 + e7CorootVec 75 = 0 := by decide
  classical
  let L := rootLineSystem .E7 isSimplyLaced_E7 valid_E7
  have h75 : e7ProjectiveLine 75 = e7ProjectiveLine 12 := by
    rw [show (75 : Fin 126) = e7ReflSelf 12 by rw [e7ReflSelf_eq_e7OppIdx]; rfl,
      e7ProjectiveLine_e7ReflSelf]
  have hstar : IsStar {e7ProjectiveLine 0, e7ProjectiveLine 2, e7ProjectiveLine 12} := by
    rw [← h75]; exact isStar_e7ProjectiveLine_triple hcor02_75
  have hmemL (γ : Fin 126) : e7ProjectiveLine γ ∈ L :=
    (mem_rootLineSystem .E7 _ _ _).mpr ⟨finCongr numRoots_E7.symm γ, rfl⟩
  have hsurj (l : ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank))) (hl : l ∈ L) :
      ∃ γ : Fin 126, e7ProjectiveLine γ = l := by
    obtain ⟨k, rfl⟩ := (mem_rootLineSystem .E7 _ _ l).mp hl
    exact ⟨finCongr numRoots_E7 k, by
      rw [e7ProjectiveLine_def]
      exact congrArg (rootLine .E7 isSimplyLaced_E7 valid_E7) (Fin.ext rfl)⟩
  have hgluon : ({e7ProjectiveLine 0, e7ProjectiveLine 2, e7ProjectiveLine 12} : Finset _) =
      e7LineSet gluonRootSet := by
    ext l; simp only [Finset.mem_insert, Finset.mem_singleton, mem_e7LineSet_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨12, by decide, rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      have hγ' : γ = 0 ∨ γ = 2 ∨ γ = 12 ∨ γ = 63 ∨ γ = 65 ∨ γ = 75 := by
        revert γ hγ; decide
      rcases hγ' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · rw [show (63 : Fin 126) = e7ReflSelf 0 by rw [e7ReflSelf_eq_e7OppIdx]; rfl,
          e7ProjectiveLine_e7ReflSelf]
        exact .inl rfl
      · rw [show (65 : Fin 126) = e7ReflSelf 2 by rw [e7ReflSelf_eq_e7OppIdx]; rfl,
          e7ProjectiveLine_e7ReflSelf]
        exact .inr (.inl rfl)
      · rw [h75]
        exact .inr (.inr rfl)
  have hne0 (γ : Fin 126) : e7ProjectiveLine γ ≠ e7ProjectiveLine 0 ↔ γ ≠ 0 ∧ γ ≠ 63 := by
    rw [ne_eq, e7ProjectiveLine_eq_iff,
      show e7ReflSelf 0 = 63 by rw [e7ReflSelf_eq_e7OppIdx]; rfl, not_or]
  have hne2 (γ : Fin 126) : e7ProjectiveLine γ ≠ e7ProjectiveLine 2 ↔ γ ≠ 2 ∧ γ ≠ 65 := by
    rw [ne_eq, e7ProjectiveLine_eq_iff,
      show e7ReflSelf 2 = 65 by rw [e7ReflSelf_eq_e7OppIdx]; rfl, not_or]
  have hne12 (γ : Fin 126) : e7ProjectiveLine γ ≠ e7ProjectiveLine 12 ↔ γ ≠ 12 ∧ γ ≠ 75 := by
    rw [ne_eq, e7ProjectiveLine_eq_iff,
      show e7ReflSelf 12 = 75 by rw [e7ReflSelf_eq_e7OppIdx]; rfl, not_or]
  refine ⟨hstar, hgluon, ?_, ?_, ?_, ?_⟩
  · ext l; rw [mem_starDecompA, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h0, h2, h12, o0, o2, o12⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne0] at h0; rw [hne2] at h2; rw [hne12] at h12
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o0 o2 o12
      have hm := (hcheckA γ).mp ⟨h0.1, h0.2, h2.1, h2.2, h12.1, h12.2, o0, o2, o12⟩
      exact ⟨γ,
        by simp only [Finset.mem_union, mem_colorRoots_iff_six, colorEigenpairSix]; exact hm,
        rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      simp only [Finset.mem_union, mem_colorRoots_iff_six, colorEigenpairSix] at hγ
      obtain ⟨g0, g63, g2, g65, g12, g75, o0, o2, o12⟩ := (hcheckA γ).mpr hγ
      exact ⟨hmemL γ, (hne0 γ).mpr ⟨g0, g63⟩, (hne2 γ).mpr ⟨g2, g65⟩, (hne12 γ).mpr ⟨g12, g75⟩,
        (lineOrthogonal_e7ProjectiveLine_iff γ 0).mpr o0,
        fun h ↦ o2 ((lineOrthogonal_e7ProjectiveLine_iff γ 2).mp h),
        fun h ↦ o12 ((lineOrthogonal_e7ProjectiveLine_iff γ 12).mp h)⟩
  · ext l; rw [mem_starDecompB, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h0, h2, h12, o0, o2, o12⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne0] at h0; rw [hne2] at h2; rw [hne12] at h12
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o0 o2 o12
      have hm := (hcheckB γ).mp ⟨h0.1, h0.2, h2.1, h2.2, h12.1, h12.2, o0, o2, o12⟩
      exact ⟨γ,
        by simp only [Finset.mem_union, mem_colorRoots_iff_six, colorEigenpairSix]; exact hm,
        rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      simp only [Finset.mem_union, mem_colorRoots_iff_six, colorEigenpairSix] at hγ
      obtain ⟨g0, g63, g2, g65, g12, g75, o0, o2, o12⟩ := (hcheckB γ).mpr hγ
      exact ⟨hmemL γ, (hne0 γ).mpr ⟨g0, g63⟩, (hne2 γ).mpr ⟨g2, g65⟩, (hne12 γ).mpr ⟨g12, g75⟩,
        fun h ↦ o0 ((lineOrthogonal_e7ProjectiveLine_iff γ 0).mp h),
        (lineOrthogonal_e7ProjectiveLine_iff γ 2).mpr o2,
        fun h ↦ o12 ((lineOrthogonal_e7ProjectiveLine_iff γ 12).mp h)⟩
  · ext l; rw [mem_starDecompC, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h0, h2, h12, o0, o2, o12⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne0] at h0; rw [hne2] at h2; rw [hne12] at h12
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o0 o2 o12
      have hm := (hcheckC γ).mp ⟨h0.1, h0.2, h2.1, h2.2, h12.1, h12.2, o0, o2, o12⟩
      exact ⟨γ,
        by simp only [Finset.mem_union, mem_colorRoots_iff_six, colorEigenpairSix]; exact hm,
        rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      simp only [Finset.mem_union, mem_colorRoots_iff_six, colorEigenpairSix] at hγ
      obtain ⟨g0, g63, g2, g65, g12, g75, o0, o2, o12⟩ := (hcheckC γ).mpr hγ
      exact ⟨hmemL γ, (hne0 γ).mpr ⟨g0, g63⟩, (hne2 γ).mpr ⟨g2, g65⟩, (hne12 γ).mpr ⟨g12, g75⟩,
        fun h ↦ o0 ((lineOrthogonal_e7ProjectiveLine_iff γ 0).mp h),
        fun h ↦ o2 ((lineOrthogonal_e7ProjectiveLine_iff γ 2).mp h),
        (lineOrthogonal_e7ProjectiveLine_iff γ 12).mpr o12⟩
  · ext l; rw [mem_starDecompD, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h0, h2, h12, o0, o2, o12⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne0] at h0; rw [hne2] at h2; rw [hne12] at h12
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o0 o2 o12
      have hm := (hcheckD γ).mp ⟨h0.1, h0.2, h2.1, h2.2, h12.1, h12.2, o0, o2, o12⟩
      exact ⟨γ, by simp only [mem_colorRoots_iff_six, colorEigenpairSix]; exact hm, rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      simp only [mem_colorRoots_iff_six, colorEigenpairSix] at hγ
      obtain ⟨g0, g63, g2, g65, g12, g75, o0, o2, o12⟩ := (hcheckD γ).mpr hγ
      exact ⟨hmemL γ, (hne0 γ).mpr ⟨g0, g63⟩, (hne2 γ).mpr ⟨g2, g65⟩, (hne12 γ).mpr ⟨g12, g75⟩,
        (lineOrthogonal_e7ProjectiveLine_iff γ 0).mpr o0,
        (lineOrthogonal_e7ProjectiveLine_iff γ 2).mpr o2,
        (lineOrthogonal_e7ProjectiveLine_iff γ 12).mpr o12⟩

end ColourAndGluons

section HyperchargeAndFermionTable

/-- Hypercharge eigenvalues `±5/3` occur on `E₇` roots iff the root lies in the `12`-root
complement `A₄ \ (A₁ × A₂)` (`e7SubRoots sl5NodeSet \ e7SubRoots smRootSet`). -/
theorem hypercharge_five_thirds_iff (γ : Fin 126) :
    (rootWeight bVecRat γ = 5 / 3 ∨ rootWeight bVecRat γ = -(5 / 3)) ↔
      γ ∈ e7SubRoots sl5NodeSet \ e7SubRoots smRootSet := by
  rw [bVecRat_def, rootWeight_smOpVecRat,
    div_six_eq_iff (m := 10) (by norm_num), div_six_eq_iff (m := -10) (by norm_num),
    rootWeightSix_eq_fastWeightSix]
  revert γ; exact forall_fin126 (by decide)

/-- Cardinality of `A₄ \ (A₁ × A₂)` inside `E₇` is `12`. -/
theorem card_a4_sdiff_sm_roots :
    (e7SubRoots sl5NodeSet \ e7SubRoots smRootSet).card = 12 := by decide

/-- The `15` charged/chiral Standard Model fermion species per generation (`e_R⁻`, `u_R^{r,g,b}`,
`d_R^{r,g,b}`, `ν_L`, `e_L⁻`, `u_L^{r,g,b}`, `d_L^{r,g,b}`). -/
inductive FermionSpecies : Type
  | eR | uRr | uRg | uRb | dRr | dRg | dRb
  | nuL | eL | uLr | uLg | uLb | dLr | dLg | dLb
  deriving DecidableEq, Repr

/-- Equivalence between `FermionSpecies` and `Fin 15` in table row order. -/
@[expose] def fermionSpeciesFinEquiv : FermionSpecies ≃ Fin 15 where
  toFun
    | .eR => 0 | .uRr => 1 | .uRg => 2 | .uRb => 3
    | .dRr => 4 | .dRg => 5 | .dRb => 6 | .nuL => 7 | .eL => 8
    | .uLr => 9 | .uLg => 10 | .uLb => 11 | .dLr => 12 | .dLg => 13 | .dLb => 14
  invFun
    | 0 => .eR | 1 => .uRr | 2 => .uRg | 3 => .uRb
    | 4 => .dRr | 5 => .dRg | 6 => .dRb | 7 => .nuL | 8 => .eL
    | 9 => .uLr | 10 => .uLg | 11 => .uLb | 12 => .dLr | 13 => .dLg | 14 => .dLb
  left_inv f := by cases f <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of `FermionSpecies` (`15` species). -/
instance instFintypeFermionSpecies : Fintype FermionSpecies :=
  Fintype.ofEquiv (Fin 15) fermionSpeciesFinEquiv.symm

@[simp] theorem card_fermionSpecies : Fintype.card FermionSpecies = 15 :=
  Fintype.card_congr fermionSpeciesFinEquiv

/-- Whether a `FermionSpecies` is a colourless lepton (`e_R⁻`, `ν_L`, `e_L⁻`). -/
@[expose] def FermionSpecies.isLepton : FermionSpecies → Bool
  | .eR | .nuL | .eL => true
  | _ => false

/-- Whether a `FermionSpecies` is a coloured quark (`u_R`, `d_R`, `u_L`, `d_L`). -/
@[expose] def FermionSpecies.isQuark (f : FermionSpecies) : Bool := !f.isLepton

/-- Simultaneous Standard Model quantum-number 4-tuple `(B, W₀, λ₃, √3 λ₈)` of an `E₇` root `γ`. -/
@[expose] def smQuantumNumbers (γ : Fin 126) : ℚ × ℚ × ℚ × ℚ :=
  (rootWeight bVecRat γ, rootWeight w0VecRat γ,
    rootWeight lambda3VecRat γ, rootWeight sqrt3Lambda8VecRat γ)

/-- Six-fold integer quantum-number 4-tuple `(6 B, 6 W₀, 6 λ₃, 6 √3 λ₈)` of an `E₇` root `γ`. -/
@[expose] def smQuantumNumbersSix (γ : Fin 126) : ℤ × ℤ × ℤ × ℤ :=
  (rootWeightSix 3 γ, rootWeightSix 0 γ, rootWeightSix 1 γ, rootWeightSix 2 γ)

/-- Sparse closed-form evaluation of `smQuantumNumbersSix γ` for `decide`. -/
@[expose] def fastQuantumNumbersSix (γ : Fin 126) : ℤ × ℤ × ℤ × ℤ :=
  (fastWeightSix 3 γ, fastWeightSix 0 γ, fastWeightSix 1 γ, fastWeightSix 2 γ)

theorem smQuantumNumbersSix_eq_fast (γ : Fin 126) :
    smQuantumNumbersSix γ = fastQuantumNumbersSix γ := by
  simp only [smQuantumNumbersSix, fastQuantumNumbersSix, rootWeightSix_eq_fastWeightSix]

/-- Exact `(B, W₀, λ₃, √3 λ₈)` quantum numbers of the `15` `FermionSpecies`. -/
@[expose] def fermionQuantumNumbers : FermionSpecies → ℚ × ℚ × ℚ × ℚ
  | .eR => (-2, 0, 0, 0)
  | .uRr => (4 / 3, 0, -1, -1)
  | .uRg => (4 / 3, 0, 1, -1)
  | .uRb => (4 / 3, 0, 0, 2)
  | .dRr => (-(2 / 3), 0, -1, -1)
  | .dRg => (-(2 / 3), 0, 1, -1)
  | .dRb => (-(2 / 3), 0, 0, 2)
  | .nuL => (-1, 1 / 2, 0, 0)
  | .eL => (-1, -(1 / 2), 0, 0)
  | .uLr => (1 / 3, 1 / 2, -1, -1)
  | .uLg => (1 / 3, 1 / 2, 1, -1)
  | .uLb => (1 / 3, 1 / 2, 0, 2)
  | .dLr => (1 / 3, -(1 / 2), -1, -1)
  | .dLg => (1 / 3, -(1 / 2), 1, -1)
  | .dLb => (1 / 3, -(1 / 2), 0, 2)

/-- Six-fold integer `(6 B, 6 W₀, 6 λ₃, 6 √3 λ₈)` quantum numbers of `FermionSpecies`. -/
@[expose] def fermionQuantumNumbersSix : FermionSpecies → ℤ × ℤ × ℤ × ℤ
  | .eR => (-12, 0, 0, 0)
  | .uRr => (8, 0, -6, -6)
  | .uRg => (8, 0, 6, -6)
  | .uRb => (8, 0, 0, 12)
  | .dRr => (-4, 0, -6, -6)
  | .dRg => (-4, 0, 6, -6)
  | .dRb => (-4, 0, 0, 12)
  | .nuL => (-6, 3, 0, 0)
  | .eL => (-6, -3, 0, 0)
  | .uLr => (2, 3, -6, -6)
  | .uLg => (2, 3, 6, -6)
  | .uLb => (2, 3, 0, 12)
  | .dLr => (2, -3, -6, -6)
  | .dLg => (2, -3, 6, -6)
  | .dLb => (2, -3, 0, 12)

/-- Full `16`-row quantum-number map on `Option FermionSpecies` (`none` = right-handed neutrino
`ν_R` with `(0, 0, 0, 0)`). -/
@[expose] def figure4QuantumNumbers : Option FermionSpecies → ℚ × ℚ × ℚ × ℚ
  | none => (0, 0, 0, 0)
  | some f => fermionQuantumNumbers f

theorem smQuantumNumbers_eq_fermion_iff_six (γ : Fin 126) (f : FermionSpecies) :
    smQuantumNumbers γ = fermionQuantumNumbers f ↔
      smQuantumNumbersSix γ = fermionQuantumNumbersSix f := by
  simp only [smQuantumNumbers, smQuantumNumbersSix, bVecRat_def, w0VecRat_def, lambda3VecRat_def,
    sqrt3Lambda8VecRat_def, rootWeight_smOpVecRat]
  cases f <;> simp only [fermionQuantumNumbers, fermionQuantumNumbersSix, Prod.mk.injEq] <;>
    exact and_congr (div_six_eq_iff (by norm_num))
      (and_congr (div_six_eq_iff (by norm_num))
        (and_congr (div_six_eq_iff (by norm_num)) (div_six_eq_iff (by norm_num))))

lemma fermionQuantumNumbers_eq_div_six (f : FermionSpecies) :
    fermionQuantumNumbers f =
      (((fermionQuantumNumbersSix f).1 : ℚ) / 6,
       ((fermionQuantumNumbersSix f).2.1 : ℚ) / 6,
       ((fermionQuantumNumbersSix f).2.2.1 : ℚ) / 6,
       ((fermionQuantumNumbersSix f).2.2.2 : ℚ) / 6) := by
  cases f <;> simp only [fermionQuantumNumbers, fermionQuantumNumbersSix] <;> norm_num

/-- All `16` rows of `figure4QuantumNumbers` (`ν_R` plus the `15` `FermionSpecies`) have pairwise
distinct `(B, W₀, λ₃, √3 λ₈)` quantum numbers. -/
theorem figure4QuantumNumbers_injective : Function.Injective figure4QuantumNumbers := by
  have hinj6 : Function.Injective fermionQuantumNumbersSix := by
    intro a b hab; revert a b hab; decide
  have hne0 : ∀ f : FermionSpecies, fermionQuantumNumbersSix f ≠ (0, 0, 0, 0) := by decide
  have hdiv6 {a b : ℤ} (h : (a : ℚ) / 6 = (b : ℚ) / 6) : a = b :=
    (div_six_eq_iff (m := b) rfl).mp h
  have hzero6 {a : ℤ} (h : (a : ℚ) / 6 = 0) : a = 0 :=
    (div_six_eq_iff (m := 0) (by norm_num)).mp h
  intro x y h
  rcases x with _ | fx <;> rcases y with _ | fy
  · rfl
  · exfalso
    dsimp only [figure4QuantumNumbers] at h
    rw [fermionQuantumNumbers_eq_div_six] at h
    simp only [Prod.mk.injEq] at h
    exact hne0 fy (Prod.ext (hzero6 h.1.symm) (Prod.ext (hzero6 h.2.1.symm)
      (Prod.ext (hzero6 h.2.2.1.symm) (hzero6 h.2.2.2.symm))))
  · exfalso
    dsimp only [figure4QuantumNumbers] at h
    rw [fermionQuantumNumbers_eq_div_six] at h
    simp only [Prod.mk.injEq] at h
    exact hne0 fx (Prod.ext (hzero6 h.1) (Prod.ext (hzero6 h.2.1)
      (Prod.ext (hzero6 h.2.2.1) (hzero6 h.2.2.2))))
  · congr 1
    dsimp only [figure4QuantumNumbers] at h
    rw [fermionQuantumNumbers_eq_div_six, fermionQuantumNumbers_eq_div_six] at h
    simp only [Prod.mk.injEq] at h
    exact hinj6 (Prod.ext (hdiv6 h.1) (Prod.ext (hdiv6 h.2.1)
      (Prod.ext (hdiv6 h.2.2.1) (hdiv6 h.2.2.2))))

/-- Opposite roots (`e7ReflSelf`) carry negated `(B, W₀, λ₃, √3 λ₈)` quantum numbers while
spanning the same projective line in `rootLineSystem .E7`. -/
theorem smQuantumNumbers_e7ReflSelf (γ : Fin 126) :
    smQuantumNumbers (e7ReflSelf γ) = -smQuantumNumbers γ ∧
      e7ProjectiveLine (e7ReflSelf γ) = e7ProjectiveLine γ :=
  ⟨by simp [smQuantumNumbers], e7ProjectiveLine_e7ReflSelf γ⟩

/-- Every root `γ` in `E₇ \ A₄` (`106` roots) either has `(B, W₀, λ₃, √3 λ₈) = (0, 0, 0, 0)` or
matches a unique `FermionSpecies` (particle) or its negation (anti-particle). -/
theorem e7_sdiff_a4_quantumNumbers_classification (γ : Fin 126)
    (hγ : γ ∉ e7SubRoots sl5NodeSet) :
    smQuantumNumbers γ = (0, 0, 0, 0) ∨
      (∃! f : FermionSpecies, smQuantumNumbers γ = fermionQuantumNumbers f) ∨
      (∃! f : FermionSpecies, smQuantumNumbers (e7ReflSelf γ) = fermionQuantumNumbers f) := by
  have hsix : smQuantumNumbersSix γ = (0, 0, 0, 0) ∨
      (∃ f : FermionSpecies, smQuantumNumbersSix γ = fermionQuantumNumbersSix f) ∨
      (∃ f : FermionSpecies, smQuantumNumbersSix (e7OppIdx γ) = fermionQuantumNumbersSix f) := by
    simp only [smQuantumNumbersSix_eq_fast]
    revert γ hγ; exact forall_fin126 (by decide)
  rcases hsix with h0 | ⟨f, hf⟩ | ⟨f, hf⟩
  · left
    simp only [smQuantumNumbersSix, Prod.mk.injEq] at h0
    simp only [smQuantumNumbers, bVecRat_def, w0VecRat_def, lambda3VecRat_def,
      sqrt3Lambda8VecRat_def, rootWeight_smOpVecRat, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    norm_num
  · right; left
    refine ⟨f, (smQuantumNumbers_eq_fermion_iff_six γ f).mpr hf, fun g hg ↦ ?_⟩
    exact Option.some.inj (figure4QuantumNumbers_injective
      (hg.symm.trans ((smQuantumNumbers_eq_fermion_iff_six γ f).mpr hf)))
  · right; right
    rw [← e7ReflSelf_eq_e7OppIdx] at hf
    refine ⟨f, (smQuantumNumbers_eq_fermion_iff_six (e7ReflSelf γ) f).mpr hf, fun g hg ↦ ?_⟩
    exact Option.some.inj (figure4QuantumNumbers_injective
      (hg.symm.trans ((smQuantumNumbers_eq_fermion_iff_six (e7ReflSelf γ) f).mpr hf)))

end HyperchargeAndFermionTable

section RightHandedNeutrinos

/-- The six roots of `e7SubRoots nuRRootSet` (the right-handed neutrino `sl₃` inside
`C_{e₇}(g_SM)`) are the unique roots in `E₇` orthogonal to every root in `A₄`. -/
theorem nuR_roots_iff_orth_a4 (γ : Fin 126) :
    γ ∈ e7SubRoots nuRRootSet ↔
      ∀ α ∈ e7SubRoots sl5NodeSet, e7RootPairing γ α = 0 := by
  have hchar : ∀ x : Fin 126,
      (x ∈ e7SubRoots nuRRootSet ↔
        (fastRootPairing x 0 = 0 ∧ fastRootPairing x 1 = 0 ∧
          fastRootPairing x 2 = 0 ∧ fastRootPairing x 3 = 0)) ∧
      (x ∈ e7SubRoots nuRRootSet →
        fastRootVec x 0 = 0 ∧ fastRootVec x 1 = 0 ∧
          fastRootVec x 2 = 0 ∧ fastRootVec x 3 = 0) :=
    forall_fin126 (by decide)
  constructor
  · intro hγ α hα
    obtain ⟨hr0, hr1, hr2, hr3⟩ := (hchar γ).2 hγ
    have hc := (Finset.mem_filter.mp hα).2
    have hc4 : e7CorootVec α 4 = 0 := hc 4 (by decide)
    have hc5 : e7CorootVec α 5 = 0 := hc 5 (by decide)
    have hc6 : e7CorootVec α 6 = 0 := hc 6 (by decide)
    rw [e7RootPairing_eq_fastRootPairing, fastRootPairing, hr0, hr1, hr2, hr3, hc4, hc5, hc6]
    ring
  · intro horth
    have p0 : fastRootPairing γ 0 = 0 :=
      (e7RootPairing_eq_fastRootPairing γ 0).symm.trans (horth 0 (by decide))
    have p1 : fastRootPairing γ 1 = 0 :=
      (e7RootPairing_eq_fastRootPairing γ 1).symm.trans (horth 1 (by decide))
    have p2 : fastRootPairing γ 2 = 0 :=
      (e7RootPairing_eq_fastRootPairing γ 2).symm.trans (horth 2 (by decide))
    have p3 : fastRootPairing γ 3 = 0 :=
      (e7RootPairing_eq_fastRootPairing γ 3).symm.trans (horth 3 (by decide))
    exact (hchar γ).1.mpr ⟨p0, p1, p2, p3⟩

/-- The six roots of `e7SubRoots nuRRootSet` are the unique roots in `E₇` with null hypercharge,
isospin, and colour `(B, W₀, λ₃, √3 λ₈) = (0, 0, 0, 0)`. -/
theorem nuR_roots_iff_null_quantumNumbers (γ : Fin 126) :
    γ ∈ e7SubRoots nuRRootSet ↔ smQuantumNumbers γ = (0, 0, 0, 0) := by
  have h0 : smQuantumNumbers γ = (0, 0, 0, 0) ↔ fastQuantumNumbersSix γ = (0, 0, 0, 0) := by
    rw [← smQuantumNumbersSix_eq_fast]
    simp only [smQuantumNumbers, smQuantumNumbersSix, Prod.mk.injEq, bVecRat_def, w0VecRat_def,
      lambda3VecRat_def, sqrt3Lambda8VecRat_def, rootWeight_smOpVecRat]
    exact and_congr (div_six_eq_iff (by norm_num))
      (and_congr (div_six_eq_iff (by norm_num))
        (and_congr (div_six_eq_iff (by norm_num)) (div_six_eq_iff (by norm_num))))
  rw [h0]
  clear h0
  revert γ; exact forall_fin126 (by decide)

/-- Explicit enumeration and `(ρ₃, √3 ρ₈)` eigenvalues of the six right-handed neutrino roots. -/
theorem nuR_roots_eq_and_generation_eigenvalues :
    e7SubRoots nuRRootSet = ({5, 6, 7, 68, 69, 70} : Finset (Fin 126)) ∧
      (e7SubRoots nuRRootSet).card = 6 ∧
      ∀ γ : Fin 126, γ ∈ e7SubRoots nuRRootSet ↔
        (rootWeight rho3VecRat γ, rootWeight sqrt3Rho8VecRat γ) ∈
          ({(2, 0), (-2, 0), (-1, 3), (1, -3), (-1, -3), (1, 3)} : Finset (ℚ × ℚ)) := by
  have hset : e7SubRoots nuRRootSet = ({5, 6, 7, 68, 69, 70} : Finset (Fin 126)) := by
    ext γ; simp only [Finset.mem_insert, Finset.mem_singleton]
    revert γ; exact forall_fin126 (by decide)
  refine ⟨hset, by rw [hset]; decide, fun γ ↦ ?_⟩
  rw [hset]
  clear hset
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, rho3VecRat_def,
    sqrt3Rho8VecRat_def, rootWeight_smOpVecRat,
    div_six_eq_iff (m := 12) (q := 2) (by norm_num),
    div_six_eq_iff (m := 0) (q := 0) (by norm_num),
    div_six_eq_iff (m := -12) (q := -2) (by norm_num),
    div_six_eq_iff (m := -6) (q := -1) (by norm_num),
    div_six_eq_iff (m := 18) (q := 3) (by norm_num),
    div_six_eq_iff (m := 6) (q := 1) (by norm_num),
    div_six_eq_iff (m := -18) (q := -3) (by norm_num),
    rootWeightSix_eq_fastWeightSix]
  revert γ; exact forall_fin126 (by decide)

end RightHandedNeutrinos

end Papers.arxiv_2012_03933
