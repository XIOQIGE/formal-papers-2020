module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Lemonnier, John van de Wetering,
   Aleks Kissinger, "Hypergraph Simplification: Linking the Path-sum Approach to the
   ZH-calculus", arXiv:2003.13564, https://arxiv.org/abs/2003.13564, DOI:
   https://doi.org/10.4204/EPTCS.340.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2003_13564.BoolPoly
public import Papers.arxiv_2003_13564.ZHDiagram
public import Papers.arxiv_2003_13564.HypergraphNormalForm
public import Papers.arxiv_2003_13564.PathSum
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bijection Between Hypergraph-Like ZH-Diagrams and Canonical Pure Path-Sums

This module formalizes Section 4 (`s:bijection`, `def:zh-data`, `eq:path-sum-eval`,
`eq:CNOT-path-sum-ZH`) of Lemonnier, van de Wetering, and Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"*
(`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.HypergraphZHData`:
  combinatorial data of a phase-labelled hypergraph-like ZH-diagram (Definition 4.1, `def:zh-data`).
* `Papers.arxiv_2003_13564.zhToPps`, `Papers.arxiv_2003_13564.ppsToZh`:
  translations $\zp{\cdot}$ and $\pz{\cdot}$ between hypergraph-like ZH-diagrams and canonical
  pure path-sum expressions (§4).

## Main results

* `Papers.arxiv_2003_13564.zhToPps_eval`, `Papers.arxiv_2003_13564.ppsToZh_eval`:
  semantic preservation of both translations (Eq. (4), `eq:path-sum-eval`).
* `Papers.arxiv_2003_13564.zhToPps_ppsToZh`, `Papers.arxiv_2003_13564.ppsToZh_zhToPps_iso`:
  exact syntactic bijection (up to permutation of spiders and H-boxes) between canonical
  hypergraph-like ZH-diagrams and canonical pure path-sum expressions (§4).
* `Papers.arxiv_2003_13564.eval_cnotZHDiag`,
  `Papers.arxiv_2003_13564.zhToPps_cnotHypergraphData_eval`:
  Example 4.2 (`eq:CNOT-path-sum-ZH`).
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

/-! ### Definition 4.1 (`def:zh-data`, `main.tex:651-660`) -/

/-- Definition 4.1 (`def:zh-data`, `main.tex:651-660`): combinatorial data of a canonical
phase-labelled hypergraph-like ZH-diagram, with non-trivial phase angles $\alpha_j \in (0, 2\pi)$
(excluding redundant `0`-phase / `1`-labelled H-boxes eliminated by `(U)`). -/
@[ext] structure HypergraphZHData (m n : ℕ) : Type where
  /-- Number of spiders $k$. -/
  spiders : ℕ
  /-- Number of H-boxes $l$. -/
  hboxes : ℕ
  /-- Incidence function $H : [l] \to \mathcal{P}([k])$. -/
  conn : Fin hboxes → Finset (Fin spiders)
  /-- Phase angle $\alpha_j \in (0, 2\pi)$ on each H-box. -/
  phase : Fin hboxes → ℝ
  /-- Input function $I : [m] \to [k]$. -/
  inFn : Fin m → Fin spiders
  /-- Output function $O : [n] \to [k]$. -/
  outFn : Fin n → Fin spiders
  /-- Distinct H-boxes are not connected to the same set of spiders (Definition 2.3). -/
  conn_injective : Function.Injective conn
  /-- Non-triviality of phase angles (`0 < α_j`). -/
  phase_pos : ∀ j, 0 < phase j
  /-- Upper bound on phase angles (`α_j < 2π`). -/
  phase_lt_two_pi : ∀ j, phase j < 2 * Real.pi

namespace HypergraphZHData

/-- Embed phase-labelled `HypergraphZHData` into general `ComplexHypergraphZHData` by setting
the H-box label to $e^{i\alpha_j}$. -/
@[expose] noncomputable def toComplex {m n : ℕ} (D : HypergraphZHData m n) :
    ComplexHypergraphZHData m n where
  spiders := D.spiders
  hboxes := D.hboxes
  conn := D.conn
  label := fun j ↦ Complex.exp (Complex.I * D.phase j)
  inFn := D.inFn
  outFn := D.outFn
  conn_injective := D.conn_injective

/-- Realize `HypergraphZHData` as a hypergraph-like open `ZHDiagram`. -/
noncomputable def toZHDiagram {m n : ℕ} (D : HypergraphZHData m n) : ZHDiagram m n :=
  D.toComplex.toZHDiagram

/-- `D.toZHDiagram` is hypergraph-like (Definition 2.3). -/
theorem toZHDiagram_isHypergraphLike {m n : ℕ} (D : HypergraphZHData m n) :
    D.toZHDiagram.IsHypergraphLike :=
  D.toComplex.toZHDiagram_isHypergraphLike

/-- Isomorphism `D₁ ≅ D₂` of hypergraph-like ZH-diagrams up to permutation of spiders and
H-boxes (`main.tex:691`). -/
structure Iso {m n : ℕ} (D₁ D₂ : HypergraphZHData m n) : Prop where
  /-- Existence of bijections on spiders and H-boxes preserving all combinatorial data. -/
  exists_equiv :
    ∃ (eS : Fin D₁.spiders ≃ Fin D₂.spiders) (eH : Fin D₁.hboxes ≃ Fin D₂.hboxes),
      (∀ j, D₂.conn (eH j) = (D₁.conn j).image eS) ∧
      (∀ j, D₂.phase (eH j) = D₁.phase j) ∧
      (∀ i, D₂.inFn i = eS (D₁.inFn i)) ∧
      (∀ i, D₂.outFn i = eS (D₁.outFn i))

end HypergraphZHData

/-! ### Translations $\zp{\cdot}$ and $\pz{\cdot}$ and Bijection Theorems -/

/-- Support of a multilinear phase polynomial: subsets with nonzero coefficient. -/
private noncomputable def ppsSupport (k : ℕ) (c : Finset (Fin k) → ℝ) :
    Finset (Finset (Fin k)) := by
  classical
  exact Finset.univ.filter fun S ↦ c S ≠ 0

private theorem mem_ppsSupport_iff (k : ℕ) (c : Finset (Fin k) → ℝ) (S : Finset (Fin k)) :
    S ∈ ppsSupport k c ↔ c S ≠ 0 := by
  classical
  simp [ppsSupport]

/-- Translation $\zp{\cdot}$ from a hypergraph-like ZH-diagram to a canonical pure path-sum
expression (`main.tex:684-688`). -/
noncomputable def zhToPps {m n : ℕ} (D : HypergraphZHData m n) : CanonicalPurePathSum m n where
  toPurePathSum :=
    { numVars := D.spiders
      inSig := D.inFn
      outSig := D.outFn
      phaseCoeff := fun S ↦ by
        classical
        exact if h : ∃ j : Fin D.hboxes, D.conn j = S then
          D.phase h.choose / (2 * Real.pi)
        else 0 }
  coeff_nonneg := fun S ↦ by
    dsimp only
    split_ifs with h
    · exact div_nonneg (le_of_lt (D.phase_pos h.choose)) (by positivity)
    · exact le_rfl
  coeff_lt_one := fun S ↦ by
    dsimp only
    split_ifs with h
    · rw [div_lt_one (by positivity)]
      exact D.phase_lt_two_pi h.choose
    · norm_num

/-- Translation $\pz{\cdot}$ reconstructing a hypergraph-like ZH-diagram from a canonical pure
path-sum expression (`main.tex:686-688`). -/
noncomputable def ppsToZh {m n : ℕ} (e : CanonicalPurePathSum m n) : HypergraphZHData m n :=
  let supp := ppsSupport e.toPurePathSum.numVars e.toPurePathSum.phaseCoeff
  let eqv := supp.equivFin
  { spiders := e.toPurePathSum.numVars
    hboxes := supp.card
    conn := fun j ↦ (eqv.symm j).1
    phase := fun j ↦ 2 * Real.pi * e.toPurePathSum.phaseCoeff (eqv.symm j).1
    inFn := e.toPurePathSum.inSig
    outFn := e.toPurePathSum.outSig
    conn_injective := fun j₁ j₂ h ↦ eqv.symm.injective (Subtype.ext h)
    phase_pos := fun j ↦ by
      have hne : e.toPurePathSum.phaseCoeff (eqv.symm j).1 ≠ 0 :=
        (mem_ppsSupport_iff _ _ _).mp (eqv.symm j).2
      have hnn := e.coeff_nonneg (eqv.symm j).1
      have hpos : 0 < e.toPurePathSum.phaseCoeff (eqv.symm j).1 :=
        lt_of_le_of_ne hnn hne.symm
      positivity
    phase_lt_two_pi := fun j ↦ by
      have hlt := e.coeff_lt_one (eqv.symm j).1
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      nlinarith }

/-- Equation (4) (`eq:path-sum-eval`, `main.tex:680-684`): translating a hypergraph-like ZH-diagram
via $\zp{\cdot}$ preserves its linear-map semantics identically. -/
theorem zhToPps_eval {m n : ℕ} (D : HypergraphZHData m n) :
    (zhToPps D).toPurePathSum.eval = D.toZHDiagram.eval := by
  classical
  rw [HypergraphZHData.toZHDiagram, ComplexHypergraphZHData.eval_toZHDiagram]
  ext out inp
  dsimp only [zhToPps, HypergraphZHData.toComplex]
  rw [PurePathSum.eval_apply, ComplexHypergraphZHData.eval_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · simp only [PurePathSum.phaseEval_apply, phaseExp_eq_exp, Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum]
    -- Restrict the product over all `S : Finset (Fin D.spiders)` to `S ∈ range D.conn`.
    have hprod_eq :
        (∏ S : Finset (Fin D.spiders),
          Complex.exp (2 * Real.pi * Complex.I *
            ((if h : ∃ j : Fin D.hboxes, D.conn j = S then
                D.phase h.choose / (2 * Real.pi) else 0) * monomialReal S x : ℝ))) =
        ∏ S ∈ Finset.univ.image D.conn,
          Complex.exp (2 * Real.pi * Complex.I *
            ((if h : ∃ j : Fin D.hboxes, D.conn j = S then
                D.phase h.choose / (2 * Real.pi) else 0) * monomialReal S x : ℝ)) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
      have hnex : ¬∃ j : Fin D.hboxes, D.conn j = S := by
        simpa [Finset.mem_image] using hnot
      simp [hnex]
    rw [hprod_eq, Finset.prod_image (fun j₁ _ j₂ _ h ↦ D.conn_injective h)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hex : ∃ j' : Fin D.hboxes, D.conn j' = D.conn j := ⟨j, rfl⟩
    have hch : hex.choose = j := D.conn_injective hex.choose_spec
    simp only [hex, ↓reduceDIte, hch]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    split_ifs with hall
    · have hmon : monomialReal (D.conn j) x = 1 := by
        simp only [monomialReal_eq_bitToReal, monomialBool_eq_decide, decide_eq_true hall,
          bitToReal_true]
      rw [hmon, mul_one]
      congr 1
      have hr : 2 * (Real.pi : ℂ) * Complex.I * ((D.phase j / (2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * (D.phase j : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have h2pic : (2 * (Real.pi : ℂ)) ≠ 0 := by
          exact_mod_cast h2pi
        field_simp [h2pic]
      exact hr
    · have hmon : monomialReal (D.conn j) x = 0 := by
        simp only [monomialReal_eq_bitToReal, monomialBool_eq_decide, decide_eq_false hall,
          bitToReal_false]
      rw [hmon, mul_zero]
      simp
  · rfl

/-- Bijection Theorem part 1 (`main.tex:689`): $\zp{\pz{e}} = e$ for every canonical pure
path-sum expression `e`. -/
theorem zhToPps_ppsToZh {m n : ℕ} (e : CanonicalPurePathSum m n) :
    zhToPps (ppsToZh e) = e := by
  classical
  ext1
  ext
  · rfl
  · rfl
  · rfl
  · -- Show `phaseCoeff` matches on every subset `S`.
    have hphase : ∀ S : Finset (Fin e.toPurePathSum.numVars),
        (zhToPps (ppsToZh e)).toPurePathSum.phaseCoeff S = e.toPurePathSum.phaseCoeff S := by
      intro S
      set supp := ppsSupport e.toPurePathSum.numVars e.toPurePathSum.phaseCoeff
      change (if h : ∃ j : Fin supp.card, (supp.equivFin.symm j).1 = S then
        (2 * Real.pi * e.toPurePathSum.phaseCoeff (supp.equivFin.symm h.choose).1) / (2 * Real.pi)
        else 0) = _
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      by_cases hS : e.toPurePathSum.phaseCoeff S ≠ 0
      · have hmem : S ∈ supp := (mem_ppsSupport_iff _ _ S).mpr hS
        have hex : ∃ j : Fin supp.card, (supp.equivFin.symm j).1 = S :=
          ⟨supp.equivFin ⟨S, hmem⟩, by simp⟩
        simp only [hex, ↓reduceDIte, hex.choose_spec]
        field_simp [h2pi]
      · push Not at hS
        have hnex : ¬∃ j : Fin supp.card, (supp.equivFin.symm j).1 = S := by
          rintro ⟨j, hj⟩
          have hmem := (supp.equivFin.symm j).2
          rw [hj] at hmem
          exact (mem_ppsSupport_iff _ _ S).mp hmem hS
        simp only [hnex, ↓reduceDIte, hS]
    exact heq_of_eq (funext hphase)

/-- Bijection Theorem part 2 (`main.tex:690`): $\pz{\zp{D}} \cong D$ up to permutation of spiders
and H-boxes for every canonical hypergraph-like ZH-diagram `D`. -/
theorem ppsToZh_zhToPps_iso {m n : ℕ} (D : HypergraphZHData m n) :
    (ppsToZh (zhToPps D)).Iso D := by
  classical
  constructor
  dsimp only [ppsToZh, zhToPps]
  let cD : Finset (Fin D.spiders) → ℝ := fun S ↦
    if h : ∃ j : Fin D.hboxes, D.conn j = S then D.phase h.choose / (2 * Real.pi) else 0
  set supp := ppsSupport D.spiders cD
  have hsupp_eq : supp = Finset.univ.image D.conn := by
    ext S
    rw [mem_ppsSupport_iff]
    simp only [cD, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_cases hex : ∃ j : Fin D.hboxes, D.conn j = S
      · exact hex
      · exfalso
        simp only [hex, ↓reduceDIte, ne_eq, not_true_eq_false] at hne
    · rintro ⟨j, rfl⟩
      have hex : ∃ j' : Fin D.hboxes, D.conn j' = D.conn j := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hpos : 0 < D.phase hex.choose / (2 * Real.pi) :=
        div_pos (D.phase_pos hex.choose) (by positivity)
      exact ne_of_gt hpos
  have hcard : supp.card = D.hboxes := by
    rw [hsupp_eq, Finset.card_image_of_injective _ D.conn_injective, Finset.card_fin]
  -- Construct `eH : Fin supp.card ≃ Fin D.hboxes` matching H-box spider sets.
  let fH : Fin supp.card → Fin D.hboxes := fun j ↦
    have hmem : (supp.equivFin.symm j).1 ∈ Finset.univ.image D.conn :=
      hsupp_eq ▸ (supp.equivFin.symm j).2
    (Finset.mem_image.mp hmem).choose
  have hfH_spec : ∀ j : Fin supp.card,
      D.conn (fH j) = (supp.equivFin.symm j).1 := fun j ↦ by
    have hmem : (supp.equivFin.symm j).1 ∈ Finset.univ.image D.conn :=
      hsupp_eq ▸ (supp.equivFin.symm j).2
    exact (Finset.mem_image.mp hmem).choose_spec.2
  have hfH_inj : Function.Injective fH := fun j₁ j₂ h ↦ by
    have h1 : (supp.equivFin.symm j₁).1 = (supp.equivFin.symm j₂).1 := by
      rw [← hfH_spec j₁, ← hfH_spec j₂, h]
    exact supp.equivFin.symm.injective (Subtype.ext h1)
  let eH : Fin supp.card ≃ Fin D.hboxes :=
    Equiv.ofBijective fH ((Fintype.bijective_iff_injective_and_card fH).mpr
      ⟨hfH_inj, by simp [hcard]⟩)
  refine ⟨Equiv.refl _, eH, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro j
    change D.conn (fH j) = ((supp.equivFin.symm j).1).image (Equiv.refl _)
    simp only [Equiv.coe_refl, Finset.image_id]
    exact hfH_spec j
  · intro j
    change D.phase (fH j) = 2 * Real.pi * cD (supp.equivFin.symm j).1
    have hspec := hfH_spec j
    have hex : ∃ j' : Fin D.hboxes, D.conn j' = (supp.equivFin.symm j).1 := ⟨fH j, hspec⟩
    have hch : hex.choose = fH j := D.conn_injective (hex.choose_spec.trans hspec.symm)
    simp only [cD, hex, ↓reduceDIte, hch]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]

/-- Reconstruction $\pz{\cdot}$ preserves the linear-map semantics identically (`main.tex:686`). -/
theorem ppsToZh_eval {m n : ℕ} (e : CanonicalPurePathSum m n) :
    (ppsToZh e).toZHDiagram.eval = e.toPurePathSum.eval := by
  rw [← zhToPps_eval (ppsToZh e), zhToPps_ppsToZh e]

/-! ### Example 4.2 (`eq:CNOT-path-sum-ZH`, `main.tex:713-723`) -/

/-- The CNOT gate as a standard ZH-diagram (control Z-spider connected to target X-spider,
`main.tex:715`). -/
@[expose] def cnotZHDiag : ZHDiagram 2 2 where
  numWires := 5
  inWire := ![0, 1]
  outWire := ![2, 3]
  nodes := [
    .zSpider [0, 2, 4],
    .xSpider [4, 1, 3]
  ]

/-- `cnotZHDiag` evaluates identically to `Cslib.Quantum.Gate.cnot` (`main.tex:715`). -/
theorem eval_cnotZHDiag :
    cnotZHDiag.eval = (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) := by
  ext out inp
  rw [Cslib.Quantum.Gate.cnot_apply]
  change (∑ a : BitString 5,
      if (∀ i : Fin 2, a (cnotZHDiag.inWire i) = inp i) ∧
         (∀ j : Fin 2, a (cnotZHDiag.outWire j) = out j)
      then (cnotZHDiag.nodes.map fun v ↦ v.weight a).prod
      else 0) = _
  have hEq : (out = Function.update inp 1 (inp 1 ^^ inp 0)) ↔
      out 0 = inp 0 ∧ out 1 = (inp 1 ^^ inp 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  rw [if_congr hEq rfl rfl]
  let mk5 (b : Bool) : BitString 5 := ![inp 0, inp 1, out 0, out 1, b]
  have hfilt : ∀ a : BitString 5,
      ((∀ i : Fin 2, a (![0, 1] i) = inp i) ∧ (∀ j : Fin 2, a (![2, 3] j) = out j)) ↔
      a = mk5 (a 4) := by
    intro a
    rw [Fin.forall_fin_two, Fin.forall_fin_two, funext_iff]
    constructor
    · rintro ⟨⟨hi0, hi1⟩, ⟨ho0, ho1⟩⟩ u
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hi1 ho0 ho1
      fin_cases u <;> simp [mk5, hi0, hi1, ho0, ho1]
    · intro h
      exact ⟨⟨by simpa [mk5] using h 0, by simpa [mk5] using h 1⟩,
             ⟨by simpa [mk5] using h 2, by simpa [mk5] using h 3⟩⟩
  have hbi :
      (∑ a : BitString 5,
        if (∀ i : Fin 2, a (cnotZHDiag.inWire i) = inp i) ∧
           (∀ j : Fin 2, a (cnotZHDiag.outWire j) = out j)
        then (cnotZHDiag.nodes.map fun v ↦ v.weight a).prod
        else 0) =
      ∑ b : Bool, (cnotZHDiag.nodes.map fun v ↦ v.weight (mk5 b)).prod := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij mk5 ?_ ?_ ?_ ?_
    · intro b _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (∀ i : Fin 2, mk5 b (![0, 1] i) = inp i) ∧
        (∀ j : Fin 2, mk5 b (![2, 3] j) = out j)
      rw [hfilt]; funext u; fin_cases u <;> rfl
    · intro b₁ _ b₂ _ h; simpa [mk5] using congrFun h 4
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      exact ⟨a 4, Finset.mem_coe.mpr (Finset.mem_univ _), ((hfilt a).mp ha.2).symm⟩
    · intro _ _; rfl
  rw [hbi, Fintype.sum_bool]
  change ((((if ∀ u ∈ ([0, 2, 4] : List (Fin 5)), mk5 true u = false then 1 else 0) +
      (if ∀ u ∈ ([0, 2, 4] : List (Fin 5)), mk5 true u = true then 1 else 0)) *
      ((if ([4, 1, 3] : List (Fin 5)).foldl (fun acc u ↦ Bool.xor acc (mk5 true u)) false = false
        then 1 else 0) * 1)) +
    (((if ∀ u ∈ ([0, 2, 4] : List (Fin 5)), mk5 false u = false then 1 else 0) +
      (if ∀ u ∈ ([0, 2, 4] : List (Fin 5)), mk5 false u = true then 1 else 0)) *
      ((if ([4, 1, 3] : List (Fin 5)).foldl (fun acc u ↦ Bool.xor acc (mk5 false u)) false = false
        then 1 else 0) * 1))) = _
  simp only [mul_one, List.foldl_cons, List.foldl_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, mk5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val]
  suffices h : ∀ a0 a1 b0 b1 : Bool,
      ((((if a0 = false ∧ b0 = false ∧ true = false then (1 : ℂ) else 0) +
          (if a0 = true ∧ b0 = true ∧ True then 1 else 0)) *
          (if (false ^^ true ^^ a1 ^^ b1) = false then 1 else 0)) +
        (((if a0 = false ∧ b0 = false ∧ True then 1 else 0) +
          (if a0 = true ∧ b0 = true ∧ false = true then 1 else 0)) *
          (if (false ^^ false ^^ a1 ^^ b1) = false then 1 else 0))) =
      if b0 = a0 ∧ b1 = (a1 ^^ a0) then 1 else 0 by
    exact h (inp 0) (inp 1) (out 0) (out 1)
  intro a0 a1 b0 b1
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp

/-- Hypergraph-like ZH-diagram of the unnormalized CNOT diagram in Example 4.2 (`main.tex:715-720`):
4 spiders $(x_1, x_2, x_3, x_4)$ and 3 $\pi$-labelled H-boxes on $\{x_2, x_3\}$, $\{x_1, x_3\}$,
$\{x_3, x_4\}$. -/
@[expose] noncomputable def cnotHypergraphData : HypergraphZHData 2 2 where
  spiders := 4
  hboxes := 3
  conn := ![({1, 2} : Finset (Fin 4)), {0, 2}, {2, 3}]
  phase := fun _ ↦ Real.pi
  inFn := ![0, 1]
  outFn := ![0, 3]
  conn_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert h; decide)
  phase_pos := fun _ ↦ Real.pi_pos
  phase_lt_two_pi := fun _ ↦ by linarith [Real.pi_pos]

/-- Translating `cnotHypergraphData` into a pure path-sum via $\zp{\cdot}$ yields the linear map
of Eq. `eq:CNOT-path-sum-ZH` (`2 • CNOT`, `main.tex:719`). -/
theorem zhToPps_cnotHypergraphData_eval :
    (zhToPps cnotHypergraphData).toPurePathSum.eval = cnotZHPurePathSum.eval := by
  rw [zhToPps_eval, HypergraphZHData.toZHDiagram, ComplexHypergraphZHData.eval_toZHDiagram]
  ext out inp
  rw [cnotZHPurePathSum_eval_apply]
  change (∑ x : BitString 4,
      if (∀ i : Fin 2, x (![0, 1] i) = inp i) ∧ (∀ j : Fin 2, x (![0, 3] j) = out j)
      then ∏ h : Fin 3,
        if ∀ s ∈ (![({1, 2} : Finset (Fin 4)), {0, 2}, {2, 3}] h), x s = true
        then Complex.exp (Complex.I * Real.pi) else 1
      else 0) = _
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    have hexpi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hexpi]
    have hr :
        (1 / 2 : ℝ) * (bitToReal (x 1) * bitToReal (x 2) +
          bitToReal (x 0) * bitToReal (x 2) + bitToReal (x 2) * bitToReal (x 3)) =
        (1 / 2 : ℝ) * bitToReal (x 1 && x 2) + (1 / 2 : ℝ) * bitToReal (x 0 && x 2) +
        (1 / 2 : ℝ) * bitToReal (x 2 && x 3) := by
      simp only [bitToReal_and]; ring
    rw [hr, phaseExp_add, phaseExp_add, phaseExp_half_bit, phaseExp_half_bit, phaseExp_half_bit]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp
  · rfl

end Papers.arxiv_2003_13564
