/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiv Akshar Yadavalli, Ravi Kunjwal,
   "Contextuality in entanglement-assisted one-shot classical communication", arXiv:2006.00469
   (v4), https://arxiv.org/abs/2006.00469, DOI: https://doi.org/10.22331/q-2022-10-13-839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_00469.CIGContextuality
public import Papers.arxiv_2006_00469.GeneralProtocol

/-!
# Peres 24-Ray / CLM10 Channel and Ideal 2-Ququart Quantum Realization

Formalization of the first half of Section 7.2's working example (`kschannelencoding.png`) from
Yadavalli–Kunjwal, *"Contextuality in entanglement-assisted one-shot classical communication"*
(`arXiv:2006.00469v4`, compiled source `ctxvsccarxivv6.tex`), under standard Lean axioms
(polytope bounds `β`, `S_NC^{max}`, and boundary/counterexample analysis continue in
`CLM10Bounds.lean`):
- Peres 24-ray / CLM10 3-regular output-uniform channel (`clm10Channel`, `clm10Encoding`),
  confusability characterization, uniform confusability `η = 1 / 3`, 9-edge parity
  KS-uncolourability (`clm10_isKSChannel`), `α(G_CLM10) = 5` (`clm10_indepNum_eq_five`), and
  classical bound without CIG `S_Cl^{max} = 17 / 18` (`clm10_classicalMaxSuccess_eq`);
- Exact rational rank-1 projectors `clm10Proj` (`clm10_admitsKSSet`) and ideal 2-ququart
  Bell-state `QuantumRealization` (`clm10IdealQR`) achieving `S = Corr = 1`, `S_imperf = 0`,
  `IsCIGKernel`, and `IsNormalizedOnDotted`.
-/

public section

namespace Papers.arxiv_2006_00469

open Matrix ProbabilityTheory InformationTheory Hypergraph
open scoped ComplexOrder Kronecker

section CombinatorialChannel

/-- Peres 24-ray configuration in `ℤ^4` (`Fin 24 → Fin 4 → ℤ`) for the CLM10 channel.
Paper correspondence: Section 7.2 & `kschannelencoding.png`, `ctxvsccarxivv6.tex:419-425`. -/
@[expose]
def clm10Ray (x : Fin 24) : Fin 4 → ℤ :=
  match x.1 with
  | 0  => ![1, 0, 0, 0]   | 1  => ![0, 1, 0, 0]
  | 2  => ![0, 0, 1, 0]   | 3  => ![0, 0, 0, 1]
  | 4  => ![1, 1, 1, 1]   | 5  => ![1, 1, -1, -1]
  | 6  => ![1, -1, 1, -1] | 7  => ![1, -1, -1, 1]
  | 8  => ![1, 1, 1, -1]  | 9  => ![1, 1, -1, 1]
  | 10 => ![1, -1, 1, 1]  | 11 => ![1, -1, -1, -1]
  | 12 => ![1, 1, 0, 0]   | 13 => ![1, -1, 0, 0]
  | 14 => ![0, 0, 1, 1]   | 15 => ![0, 0, 1, -1]
  | 16 => ![1, 0, 1, 0]   | 17 => ![1, 0, -1, 0]
  | 18 => ![0, 1, 0, 1]   | 19 => ![0, 1, 0, -1]
  | 20 => ![1, 0, 0, 1]   | 21 => ![1, 0, 0, -1]
  | 22 => ![0, 1, 1, 0]   | _  => ![0, 1, -1, 0]

/-- Tuple of 4 ray indices forming the `y`-th solid orthogonal basis of CLM10. -/
@[expose]
def clm10SolidQuad (y : Fin 18) : Fin 24 × Fin 24 × Fin 24 × Fin 24 :=
  match y.1 with
  | 0  => (0, 1, 14, 15)  | 1  => (0, 2, 18, 19)
  | 2  => (0, 3, 22, 23)  | 3  => (1, 2, 20, 21)
  | 4  => (1, 3, 16, 17)  | 5  => (2, 3, 12, 13)
  | 6  => (4, 5, 13, 15)  | 7  => (4, 6, 17, 19)
  | 8  => (4, 7, 21, 23)  | 9  => (5, 6, 20, 22)
  | 10 => (5, 7, 16, 18)  | 11 => (6, 7, 12, 14)
  | 12 => (8, 9, 13, 14)  | 13 => (8, 10, 17, 18)
  | 14 => (8, 11, 20, 23) | 15 => (9, 10, 21, 22)
  | 16 => (9, 11, 16, 19) | _  => (10, 11, 12, 15)

/-- Decidable membership predicate for ray `x` in the `y`-th solid basis `clm10SolidBasis y`. -/
@[expose]
def clm10SolidMem (y : Fin 18) (x : Fin 24) : Bool :=
  let q := clm10SolidQuad y
  x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2

/-- The 18 solid 4-ray orthogonal tetrads `Y_0, …, Y_17` of the CLM10 channel hypergraph.
Paper correspondence: Section 7.2 & `kschannelencoding.png` (a), `ctxvsccarxivv6.tex:419-425`. -/
def clm10SolidBasis (y : Fin 18) : Finset (Fin 24) :=
  let q := clm10SolidQuad y
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

/-- Message index `m = x / 4 ∈ Fin 6` associated to ray `x ∈ Fin 24`. -/
@[expose]
def clm10MsgOf (x : Fin 24) : Fin 6 :=
  ⟨x.1 / 4, by omega⟩

lemma clm10MsgOf_def (x : Fin 24) : clm10MsgOf x = ⟨x.1 / 4, by omega⟩ := rfl

@[simp]
lemma clm10MsgOf_val (x : Fin 24) : (clm10MsgOf x).1 = x.1 / 4 := rfl

/-- The 6 dotted 4-ray bases `X_0, …, X_5` (`X_m = {4m, 4m+1, 4m+2, 4m+3}`).
Paper correspondence: Section 7.2 & `kschannelencoding.png` (b), `ctxvsccarxivv6.tex:419-425`. -/
@[expose]
def clm10DottedBasis (m : Fin 6) : Finset (Fin 24) :=
  {⟨4 * m.1, by omega⟩, ⟨4 * m.1 + 1, by omega⟩,
    ⟨4 * m.1 + 2, by omega⟩, ⟨4 * m.1 + 3, by omega⟩}

/-- The CLM10 3-regular output-uniform classical channel (`N(y | x) = 1/3` if `x ∈ Y_y`).
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:419-425,589-591`. -/
noncomputable def clm10Channel (x : Fin 24) (y : Fin 18) : ℝ :=
  if x ∈ clm10SolidBasis y then (3 : ℝ)⁻¹ else 0

lemma clm10Channel_def (x : Fin 24) (y : Fin 18) :
    clm10Channel x y = if x ∈ clm10SolidBasis y then (3 : ℝ)⁻¹ else 0 := by rfl

@[simp]
lemma clm10Channel_apply (x : Fin 24) (y : Fin 18) :
    clm10Channel x y = if x ∈ clm10SolidBasis y then (3 : ℝ)⁻¹ else 0 := by rfl

/-- The CLM10 6-message encoding `{X_m}_{m ∈ Fin 6}` over `clm10Channel`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:419-425`. -/
def clm10Encoding (m : Fin 6) : Set (Fin 24) :=
  (clm10DottedBasis m : Set (Fin 24))

lemma clm10Encoding_def (m : Fin 6) :
    clm10Encoding m = (clm10DottedBasis m : Set (Fin 24)) := by rfl

@[simp]
lemma mem_clm10Encoding {m : Fin 6} {x : Fin 24} :
    x ∈ clm10Encoding m ↔ x ∈ clm10DottedBasis m := Iff.rfl

lemma mem_clm10SolidBasis_iff {y : Fin 18} {x : Fin 24} :
    x ∈ clm10SolidBasis y ↔ clm10SolidMem y x = true := by
  simp [clm10SolidBasis, clm10SolidMem, Bool.or_eq_true, or_assoc]

lemma mem_clm10DottedBasis_iff {m : Fin 6} {x : Fin 24} :
    x ∈ clm10DottedBasis m ↔ clm10MsgOf x = m := by
  simp only [clm10DottedBasis, clm10MsgOf, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

lemma mem_outputSupport_clm10Channel {x : Fin 24} {y : Fin 18} :
    y ∈ outputSupport clm10Channel x ↔ x ∈ clm10SolidBasis y := by
  rw [mem_outputSupport, clm10Channel_apply]
  by_cases h : x ∈ clm10SolidBasis y <;> simp [h]

lemma mem_inputSupport_clm10Channel {y : Fin 18} {x : Fin 24} :
    x ∈ inputSupport clm10Channel y ↔ x ∈ clm10SolidBasis y :=
  mem_outputSupport_clm10Channel

private lemma clm10SolidQuad_pairwise_ne :
    ∀ y : Fin 18, let q := clm10SolidQuad y
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by decide

lemma sum_clm10SolidBasis {M : Type*} [AddCommMonoid M] (y : Fin 18) (f : Fin 24 → M) :
    ∑ x ∈ clm10SolidBasis y, f x =
      let q := clm10SolidQuad y; f q.1 + f q.2.1 + f q.2.2.1 + f q.2.2.2 := by
  have hne := clm10SolidQuad_pairwise_ne y; dsimp only [clm10SolidBasis]
  rw [Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_pair hne.2.2.2.2.2]
  abel

lemma sum_clm10DottedBasis {M : Type*} [AddCommMonoid M] (m : Fin 6) (f : Fin 24 → M) :
    ∑ x ∈ clm10DottedBasis m, f x =
      f ⟨4 * m.1, by omega⟩ + f ⟨4 * m.1 + 1, by omega⟩ +
        f ⟨4 * m.1 + 2, by omega⟩ + f ⟨4 * m.1 + 3, by omega⟩ := by
  dsimp only [clm10DottedBasis]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_pair (by simp [Fin.ext_iff])]
  abel

lemma clm10_solidDegree_eq_three :
    ∀ x : Fin 24, (∑ y : Fin 18, if clm10SolidMem y x then (1 : ℕ) else 0) = 3 := by decide

private lemma clm10_sharedSolid_card :
    ∀ x x' : Fin 24,
      (∑ y : Fin 18, if clm10SolidMem y x && clm10SolidMem y x' then (1 : ℕ) else 0) =
        if x = x' then 3 else if dotProduct (clm10Ray x) (clm10Ray x') = 0 then 1 else 0 := by
  decide

private lemma clm10_dotProduct_self_pos :
    ∀ x : Fin 24, 0 < dotProduct (clm10Ray x) (clm10Ray x) := by decide

lemma clm10_dotted_orthog :
    ∀ m : Fin 6, ∀ x x' : Fin 24,
      clm10MsgOf x = m → clm10MsgOf x' = m → x ≠ x' →
        dotProduct (clm10Ray x) (clm10Ray x') = 0 := by decide

/-- `clm10Channel` is 3-regular and output-uniform (`k = 3`).
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:589-591`. -/
theorem clm10Channel_kRegularOutputUniform : IsKRegularOutputUniform clm10Channel 3 := by
  classical
  refine ⟨by norm_num, fun x ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · rw [Finset.card_filter, ← clm10_solidDegree_eq_three x]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hy : clm10SolidMem y x <;> simp [mem_clm10SolidBasis_iff, hy]
  · rw [clm10Channel_apply, mem_outputSupport_clm10Channel]; norm_num

/-- `clm10Channel` is a discrete Markov kernel. -/
theorem clm10Channel_kernel : IsDiscreteMarkovKernel clm10Channel :=
  clm10Channel_kRegularOutputUniform.isDiscreteMarkovKernel

private lemma clm10_sharedSolid_sum_nat (x x' : Fin 24) :
    (∑ y : Fin 18, if x ∈ clm10SolidBasis y ∧ x' ∈ clm10SolidBasis y then (1 : ℕ) else 0) =
      if x = x' then 3 else if dotProduct (clm10Ray x) (clm10Ray x') = 0 then 1 else 0 := by
  rw [← clm10_sharedSolid_card x x']
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h1 : clm10SolidMem y x <;> by_cases h2 : clm10SolidMem y x' <;>
    simp [mem_clm10SolidBasis_iff, h1, h2]

private lemma clm10_sharedSolid_filter_card (x x' : Fin 24) :
    (Finset.univ.filter fun y : Fin 18 ↦
      x ∈ clm10SolidBasis y ∧ x' ∈ clm10SolidBasis y).card =
      if x = x' then 3 else if dotProduct (clm10Ray x) (clm10Ray x') = 0 then 1 else 0 := by
  rw [Finset.card_filter, clm10_sharedSolid_sum_nat]

/-- Two inputs in `clm10Channel` are adjacent in the confusability graph iff they are distinct
and their Peres rays are orthogonal.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:419-425,599`. -/
theorem clm10_confusability_iff_orthog (x x' : Fin 24) :
    (confusabilityGraph clm10Channel).Adj x x' ↔
      x ≠ x' ∧ dotProduct (clm10Ray x) (clm10Ray x') = 0 := by
  rw [confusabilityGraph_adj, confusable_iff]
  simp_rw [← mem_outputSupport, mem_outputSupport_clm10Channel]
  refine ⟨fun ⟨hne, y, hyx, hyx'⟩ ↦ ⟨hne, by_contra fun hdot ↦ ?_⟩, fun ⟨hne, hdot⟩ ↦ ?_⟩
  · have hpos : 0 < (Finset.univ.filter fun y : Fin 18 ↦
        x ∈ clm10SolidBasis y ∧ x' ∈ clm10SolidBasis y).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx, hyx'⟩⟩
    rw [clm10_sharedSolid_filter_card] at hpos; simp [hne, hdot] at hpos
  · have hpos : 0 < (Finset.univ.filter fun y : Fin 18 ↦
        x ∈ clm10SolidBasis y ∧ x' ∈ clm10SolidBasis y).card := by
      rw [clm10_sharedSolid_filter_card]; simp [hne, hdot]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨hne, y, (Finset.mem_filter.mp hy).2⟩

/-- `clm10Encoding` is a valid encoding of 6 disjoint 4-cliques over `clm10Channel`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:419-425`. -/
theorem clm10Encoding_isEncoding : IsEncoding clm10Channel clm10Encoding := by
  refine ⟨fun m x hx x' hx' hne ↦ ?_, fun m₁ m₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · rw [clm10_confusability_iff_orthog]
    exact ⟨hne, clm10_dotted_orthog m x x'
      (mem_clm10DottedBasis_iff.mp hx) (mem_clm10DottedBasis_iff.mp hx') hne⟩
  · exact hne ((mem_clm10DottedBasis_iff.mp hx₁).symm.trans (mem_clm10DottedBasis_iff.mp hx₂))

/-- Every distinct confusable pair `{x, x'}` shares exactly one solid hyperedge, so its
confusability equals `η(x, x') = 1 / 3`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:589-591`. -/
theorem clm10_eta_eq_one_third {x x' : Fin 24}
    (hadj : (confusabilityGraph clm10Channel).Adj x x') :
    confusabilityEta clm10Channel x x' = 1 / 3 := by
  obtain ⟨hne, hdot⟩ := (clm10_confusability_iff_orthog x x').mp hadj
  rw [confusabilityEta_def]
  have hterm (y : Fin 18) : clm10Channel x y * (if 0 < clm10Channel x' y then (1 : ℝ) else 0) =
      ((if x ∈ clm10SolidBasis y ∧ x' ∈ clm10SolidBasis y then (1 : ℕ) else 0 : ℕ) : ℝ) *
        (3 : ℝ)⁻¹ := by
    by_cases hx : x ∈ clm10SolidBasis y <;> by_cases hx' : x' ∈ clm10SolidBasis y <;>
      simp [clm10Channel_apply, hx, hx']
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, clm10_sharedSolid_sum_nat]
  simp [hne, hdot]

private lemma clm10_msgPairEtaSet_eq : msgPairEtaSet clm10Channel clm10Encoding = {1 / 3} := by
  ext r; simp only [mem_msgPairEtaSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨m, _, hx, _, hx', hne, hr⟩ ↦
    hr ▸ clm10_eta_eq_one_third (clm10Encoding_isEncoding.1 m hx hx' hne), ?_⟩
  rintro rfl
  have hm (x : Fin 24) (hx : clm10MsgOf x = 0) : x ∈ clm10Encoding 0 :=
    mem_clm10Encoding.mpr (mem_clm10DottedBasis_iff.mpr hx)
  exact ⟨0, 0, hm 0 (by decide), 1, hm 1 (by decide), by decide,
    clm10_eta_eq_one_third (clm10Encoding_isEncoding.1 0 (hm 0 (by decide)) (hm 1 (by decide))
      (by decide))⟩

/-- Minimum pairwise confusability within `clm10Encoding` is `η_min = 1 / 3`. -/
theorem clm10_etaMin_eq_one_third : etaMin clm10Channel clm10Encoding = 1 / 3 := by
  rw [etaMin_def, clm10_msgPairEtaSet_eq, csInf_singleton]

/-- Maximum pairwise confusability within `clm10Encoding` is `η_max = 1 / 3`. -/
theorem clm10_etaMax_eq_one_third : etaMax clm10Channel clm10Encoding = 1 / 3 := by
  rw [etaMax_def, clm10_msgPairEtaSet_eq, csSup_singleton]

private def clm10ParityEdges : Finset (Fin 18) := {0, 1, 3, 6, 7, 9, 12, 13, 15}
private lemma clm10ParityEdges_card : clm10ParityEdges.card = 9 := by decide
private lemma clm10ParityEdges_degree_even :
    ∀ x : Fin 24, 2 ∣ ∑ y ∈ clm10ParityEdges, if clm10SolidMem y x then (1 : ℕ) else 0 := by
  decide

/-- `clm10Channel` is a Kochen–Specker channel, proved via the 9-solid-edge parity proof
(`Y_{0,1,3,6,7,9,12,13,15}` where every ray has degree `0` or `2`).
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425`. -/
theorem clm10_isKSChannel : IsKSChannel clm10Channel := by
  rintro ⟨f, hf⟩
  have hedge (y : Fin 18) :
      (∑ x : Fin 24, if clm10SolidMem y x && f x then (1 : ℕ) else 0) = 1 := by
    obtain ⟨x₀, ⟨hx₀e, hx₀f⟩, huniq⟩ := hf (inputSupport clm10Channel y) ⟨y, rfl⟩
    rw [mem_inputSupport_clm10Channel, mem_clm10SolidBasis_iff] at hx₀e
    refine (Finset.sum_eq_single x₀ (fun x _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hx₀e, hx₀f])
    by_cases hm : clm10SolidMem y x && f x
    · simp only [Bool.and_eq_true] at hm
      exact absurd (huniq x ⟨mem_inputSupport_clm10Channel.mpr
        (mem_clm10SolidBasis_iff.mpr hm.1), hm.2⟩) hne
    · simp [hm]
  have hsum9 : (∑ y ∈ clm10ParityEdges,
      ∑ x : Fin 24, if clm10SolidMem y x && f x then (1 : ℕ) else 0) = 9 := by
    simp_rw [hedge, Finset.sum_const, smul_eq_mul, mul_one, clm10ParityEdges_card]
  rw [Finset.sum_comm] at hsum9
  have hdiv2 : 2 ∣ 9 := hsum9 ▸ Finset.dvd_sum fun x _ ↦ by
    by_cases hfx : f x = true <;> [simpa [hfx] using clm10ParityEdges_degree_even x; simp [hfx]]
  omega

private def clm10Cover3 (a b : Fin 4) :
    (Fin 24 × Fin 24 × Fin 24) × (Fin 24 × Fin 24 × Fin 24) × (Fin 24 × Fin 24 × Fin 24) :=
  match a.1, b.1 with
  | 0, 0 => ((10, 11, 12), (9, 11, 16), (8, 11, 20))
  | 0, 1 => ((10, 11, 12), (8, 10, 17), (9, 10, 21))
  | 0, 2 => ((8, 9, 13), (9, 11, 16), (9, 10, 21))
  | 0, _ => ((8, 9, 13), (8, 10, 17), (8, 11, 20))
  | 1, 0 => ((10, 11, 12), (8, 10, 18), (9, 10, 22))
  | 1, 1 => ((10, 11, 12), (9, 11, 19), (8, 11, 23))
  | 1, 2 => ((8, 9, 13), (8, 10, 18), (8, 11, 23))
  | 1, _ => ((8, 9, 13), (9, 11, 19), (9, 10, 22))
  | 2, 0 => ((8, 9, 14), (9, 11, 16), (9, 10, 22))
  | 2, 1 => ((8, 9, 14), (8, 10, 17), (8, 11, 23))
  | 2, 2 => ((10, 11, 15), (9, 11, 16), (8, 11, 23))
  | 2, _ => ((10, 11, 15), (8, 10, 17), (9, 10, 22))
  | _, 0 => ((8, 9, 14), (8, 10, 18), (8, 11, 20))
  | _, 1 => ((8, 9, 14), (9, 11, 19), (9, 10, 21))
  | _, 2 => ((10, 11, 15), (8, 10, 18), (9, 10, 21))
  | _, _ => ((10, 11, 15), (9, 11, 19), (8, 11, 20))

private def clm10TripleSet (t : Fin 24 × Fin 24 × Fin 24) : Finset (Fin 24) := {t.1, t.2.1, t.2.2}

private lemma clm10Cover3_isClique :
    ∀ a b : Fin 4, ∀ k : Fin 3,
      let c := clm10Cover3 a b
      let t := match k.1 with | 0 => c.1 | 1 => c.2.1 | _ => c.2.2
      (t.1 ≠ t.2.1 → dotProduct (clm10Ray t.1) (clm10Ray t.2.1) = 0) ∧
      (t.1 ≠ t.2.2 → dotProduct (clm10Ray t.1) (clm10Ray t.2.2) = 0) ∧
      (t.2.1 ≠ t.2.2 → dotProduct (clm10Ray t.2.1) (clm10Ray t.2.2) = 0) := by decide

private lemma clm10Cover3_covers :
    ∀ a b : Fin 4, ∀ z : Fin 24,
      let x0 : Fin 24 := ⟨a.1, by omega⟩; let x1 : Fin 24 := ⟨4 + b.1, by omega⟩
      let c := clm10Cover3 a b
      z = x0 ∨ z = x1 ∨
        (x0 ≠ z ∧ dotProduct (clm10Ray x0) (clm10Ray z) = 0) ∨
        (x1 ≠ z ∧ dotProduct (clm10Ray x1) (clm10Ray z) = 0) ∨
        (z == c.1.1 || z == c.1.2.1 || z == c.1.2.2) = true ∨
        (z == c.2.1.1 || z == c.2.1.2.1 || z == c.2.1.2.2) = true ∨
        (z == c.2.2.1 || z == c.2.2.2.1 || z == c.2.2.2.2) = true := by decide

private lemma clm10_mis5_indep :
    let I : Finset (Fin 24) := {0, 4, 8, 12, 16}
    ∀ x ∈ I, ∀ x' ∈ I, x ≠ x' → dotProduct (clm10Ray x) (clm10Ray x') ≠ 0 := by decide

private lemma card_inter_clique_le_one {s C : Finset (Fin 24)}
    (hs : (confusabilityGraph clm10Channel).IsIndepSet (s : Set (Fin 24)))
    (hC : (confusabilityGraph clm10Channel).IsClique (C : Set (Fin 24))) :
    (s ∩ C).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ ha _ hb ↦ by_contra fun hne ↦
    hs (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hne
      (hC (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hne)

private lemma clm10_triple_isClique (t : Fin 24 × Fin 24 × Fin 24)
    (ht : (t.1 ≠ t.2.1 → dotProduct (clm10Ray t.1) (clm10Ray t.2.1) = 0) ∧
      (t.1 ≠ t.2.2 → dotProduct (clm10Ray t.1) (clm10Ray t.2.2) = 0) ∧
      (t.2.1 ≠ t.2.2 → dotProduct (clm10Ray t.2.1) (clm10Ray t.2.2) = 0)) :
    (confusabilityGraph clm10Channel).IsClique (clm10TripleSet t : Set (Fin 24)) := by
  intro x hx x' hx' hne; rw [clm10_confusability_iff_orthog]; refine ⟨hne, ?_⟩
  simp only [clm10TripleSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hx'
  rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
    (first
      | exact absurd rfl hne | exact ht.1 hne | exact ht.2.1 hne | exact ht.2.2 hne
      | exact (dotProduct_comm _ _).trans (ht.1 hne.symm)
      | exact (dotProduct_comm _ _).trans (ht.2.1 hne.symm)
      | exact (dotProduct_comm _ _).trans (ht.2.2 hne.symm))

private lemma clm10_indepSet_card_le_five {s : Finset (Fin 24)}
    (hs : (confusabilityGraph clm10Channel).IsIndepSet (s : Set (Fin 24))) :
    s.card ≤ 5 := by
  have hm_le (m : Fin 6) : (s ∩ clm10DottedBasis m).card ≤ 1 :=
    card_inter_clique_le_one hs (clm10Encoding_isEncoding.1 m)
  have hempty (m₀ : Fin 6) (hm₀ : ¬ (s ∩ clm10DottedBasis m₀).Nonempty) : s.card ≤ 5 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
        (fun m ↦ s ∩ clm10DottedBasis m) := fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr
      fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp (clm10Encoding_isEncoding.2 m₁ m₂ hne)
        (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
    have hpart : s.card = ∑ m : Fin 6, (s ∩ clm10DottedBasis m).card := by
      rw [← Finset.card_biUnion hdisj]; congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
      exact ⟨fun hx ↦ ⟨clm10MsgOf x, hx, mem_clm10DottedBasis_iff.mpr rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hc₀ : (s ∩ clm10DottedBasis m₀).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hm₀)
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 6))
      (fun m ↦ (s ∩ clm10DottedBasis m).card) (Finset.mem_univ m₀)
    have hle_sum := Finset.sum_le_sum (s := Finset.univ.erase m₀) fun m _ ↦ hm_le m
    simp only [Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ m₀),
      Finset.card_univ, Fintype.card_fin] at hle_sum
    omega
  by_cases h0 : (s ∩ clm10DottedBasis 0).Nonempty
  · by_cases h1 : (s ∩ clm10DottedBasis 1).Nonempty
    · obtain ⟨x0, hx0⟩ := h0; obtain ⟨x1, hx1⟩ := h1
      have hx0m := mem_clm10DottedBasis_iff.mp (Finset.mem_inter.mp hx0).2
      have hx1m := mem_clm10DottedBasis_iff.mp (Finset.mem_inter.mp hx1).2
      let a : Fin 4 := ⟨x0.1, by simp [clm10MsgOf, Fin.ext_iff] at hx0m; omega⟩
      let b : Fin 4 := ⟨x1.1 - 4, by simp [clm10MsgOf, Fin.ext_iff] at hx1m; omega⟩
      have hx0_eq : x0 = ⟨a.1, by omega⟩ := Fin.ext rfl
      have hx1_eq : x1 = ⟨4 + b.1, by omega⟩ :=
        Fin.ext (by dsimp [b]; simp [clm10MsgOf, Fin.ext_iff] at hx1m; omega)
      let c := clm10Cover3 a b
      have hsub : s ⊆ ({x0, x1} : Finset (Fin 24)) ∪
          clm10TripleSet c.1 ∪ clm10TripleSet c.2.1 ∪ clm10TripleSet c.2.2 := fun z hz ↦ by
        rcases clm10Cover3_covers a b z with
          hz0 | hz1 | ⟨hne0, hd0⟩ | ⟨hne1, hd1⟩ | hzC | hzC | hzC
        · simp [hz0, hx0_eq]
        · simp [hz1, hx1_eq]
        · rw [← hx0_eq] at hne0 hd0
          exact absurd ((clm10_confusability_iff_orthog x0 z).mpr ⟨hne0, hd0⟩)
            (hs (Finset.mem_inter.mp hx0).1 hz hne0)
        · rw [← hx1_eq] at hne1 hd1
          exact absurd ((clm10_confusability_iff_orthog x1 z).mpr ⟨hne1, hd1⟩)
            (hs (Finset.mem_inter.mp hx1).1 hz hne1)
        all_goals (simp [clm10TripleSet, Bool.or_eq_true, c] at hzC ⊢; tauto)
      have hle (A B : Finset (Fin 24)) : (s ∩ (A ∪ B)).card ≤ (s ∩ A).card + (s ∩ B).card :=
        Finset.inter_union_distrib_left s A B ▸ Finset.card_union_le _ _
      have hsum_le : s.card ≤ (s ∩ ({x0, x1} : Finset (Fin 24))).card +
          (s ∩ clm10TripleSet c.1).card + (s ∩ clm10TripleSet c.2.1).card +
          (s ∩ clm10TripleSet c.2.2).card := by
        have h1 := hle ({x0, x1} ∪ clm10TripleSet c.1 ∪ clm10TripleSet c.2.1)
          (clm10TripleSet c.2.2)
        have h2 := hle ({x0, x1} ∪ clm10TripleSet c.1) (clm10TripleSet c.2.1)
        have h3 := hle {x0, x1} (clm10TripleSet c.1)
        conv_lhs => rw [← Finset.inter_eq_left.mpr hsub]
        omega
      have hs01 : (s ∩ ({x0, x1} : Finset (Fin 24))).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have hcov (t) (ht : _) := card_inter_clique_le_one hs (clm10_triple_isClique t ht)
      have hc1 := hcov _ (clm10Cover3_isClique a b 0)
      have hc2 := hcov _ (clm10Cover3_isClique a b 1)
      have hc3 := hcov _ (clm10Cover3_isClique a b 2)
      change (s ∩ clm10TripleSet c.1).card ≤ 1 at hc1
      change (s ∩ clm10TripleSet c.2.1).card ≤ 1 at hc2
      change (s ∩ clm10TripleSet c.2.2).card ≤ 1 at hc3
      omega
    · exact hempty 1 h1
  · exact hempty 0 h0

/-- The independence number of the CLM10 confusability graph is `α(G(clm10Channel)) = 5 < 6`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425,599`. -/
theorem clm10_indepNum_eq_five : (confusabilityGraph clm10Channel).indepNum = 5 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (confusabilityGraph clm10Channel).exists_isNIndepSet_indepNum
    exact hs.card_eq ▸ clm10_indepSet_card_le_five hs.isIndepSet
  · let I : Finset (Fin 24) := {0, 4, 8, 12, 16}
    have his : (confusabilityGraph clm10Channel).IsIndepSet (I : Set (Fin 24)) :=
      fun x hx x' hx' hne hadj ↦ clm10_mis5_indep x hx x' hx' hne
        ((clm10_confusability_iff_orthog x x').mp hadj).2
    simpa [show I.card = 5 by decide] using SimpleGraph.IsIndepSet.card_le_indepNum his

/-- Uniform message prior `p(m) = 1 / 6` over `Fin 6`. -/
@[expose] noncomputable def clm10UniformPrior : Fin 6 → ℝ := fun _ ↦ (6 : ℝ)⁻¹

lemma clm10UniformPrior_def : clm10UniformPrior = fun _ : Fin 6 ↦ (6 : ℝ)⁻¹ := rfl

@[simp]
lemma clm10UniformPrior_apply (m : Fin 6) : clm10UniformPrior m = (6 : ℝ)⁻¹ := rfl

lemma clm10UniformPrior_isProbDist : IsProbDist clm10UniformPrior :=
  ⟨fun _ ↦ by norm_num [clm10UniformPrior], by simp [clm10UniformPrior]⟩

private lemma clm10_classicalDetSuccess_le (fA : Fin 6 → Fin 24) (fB : Fin 18 → Fin 6) :
    classicalDetSuccess clm10UniformPrior clm10Channel fA fB ≤ 17 / 18 := by
  let S (m : Fin 6) := Finset.univ.filter fun y : Fin 18 ↦ fA m ∈ clm10SolidBasis y ∧ fB y = m
  let Yof (x : Fin 24) := Finset.univ.filter fun y : Fin 18 ↦ x ∈ clm10SolidBasis y
  have hYof_card (x : Fin 24) : (Yof x).card = 3 := by
    simpa only [mem_outputSupport_clm10Channel] using (clm10Channel_kRegularOutputUniform.2 x).1
  have hS_sub (m : Fin 6) : S m ⊆ Yof (fA m) :=
    fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩
  have hS_le (m : Fin 6) : (S m).card ≤ 3 :=
    (Finset.card_le_card (hS_sub m)).trans_eq (hYof_card (fA m))
  have hsum_card_lt : ∑ m : Fin 6, (S m).card ≤ 17 := by
    by_contra! hgt
    have hS_eq3 (m : Fin 6) : (S m).card = 3 := by_contra fun hne ↦ by
      have hlt := Finset.sum_lt_sum (fun m' _ ↦ hS_le m')
        ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hS_le m) hne⟩
      simp at hlt; omega
    have hS_eq (m : Fin 6) : S m = Yof (fA m) :=
      Finset.eq_of_subset_of_card_le (hS_sub m) (by rw [hS_eq3 m, hYof_card (fA m)])
    have hdisjY {m₁ m₂ : Fin 6} (hne : m₁ ≠ m₂) : Disjoint (Yof (fA m₁)) (Yof (fA m₂)) :=
      Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        rw [← hS_eq m₁] at hy₁; rw [← hS_eq m₂] at hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.2.symm.trans (Finset.mem_filter.mp hy₂).2.2)
    have hinj : Function.Injective fA := fun m₁ m₂ heq ↦ by_contra fun hne ↦ by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by rw [hYof_card]; norm_num : 0 < (Yof (fA m₁)).card)
      exact (Finset.disjoint_left.mp (hdisjY hne) hy) (heq ▸ hy)
    have hind : (confusabilityGraph clm10Channel).IsIndepSet (Set.range fA) := by
      rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne ⟨_, y, hy₁, hy₂⟩
      rw [mem_outputSupport_clm10Channel] at hy₁ hy₂
      exact Finset.disjoint_left.mp (hdisjY fun h ↦ hne (congrArg fA h))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy₁⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy₂⟩)
    have h6 := card_msg_le_indepNum_of_zeroErrorSelector clm10Channel
      (fun _ ↦ Set.univ) fA (fun _ ↦ Set.mem_univ _) hinj hind
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, clm10_indepNum_eq_five] at h6; omega
  have hterm (m : Fin 6) :
      (∑ y : Fin 18, clm10Channel (fA m) y * (if m = fB y then (1 : ℝ) else 0)) =
        (3 : ℝ)⁻¹ * ((S m).card : ℝ) := by
    have h1 (y : Fin 18) : clm10Channel (fA m) y * (if m = fB y then (1 : ℝ) else 0) =
        ((if fA m ∈ clm10SolidBasis y ∧ fB y = m then (1 : ℕ) else 0 : ℕ) : ℝ) *
          (3 : ℝ)⁻¹ := by
      by_cases hy : fA m ∈ clm10SolidBasis y <;> by_cases hb : fB y = m <;>
        simp [clm10Channel_apply, hy, hb, Ne.symm]
    simp_rw [h1, ← Finset.sum_mul, ← Nat.cast_sum, ← Finset.card_filter]; dsimp only [S]; ring
  rw [classicalDetSuccess_def]; simp_rw [clm10UniformPrior, hterm, ← Finset.mul_sum, ← Nat.cast_sum]
  have hcast : ((∑ m : Fin 6, (S m).card : ℕ) : ℝ) ≤ 17 := by exact_mod_cast hsum_card_lt
  linarith

private lemma clm10_classicalDet_witness_eq :
    let fA : Fin 6 → Fin 24 := fun m ↦ ⟨4 * m.1, by omega⟩
    let fB : Fin 18 → Fin 6 := ![0, 0, 0, 5, 4, 3, 1, 1, 1, 5, 4, 3, 2, 2, 2, 0, 4, 3]
    classicalDetSuccess clm10UniformPrior clm10Channel fA fB = 17 / 18 := by
  intro fA fB
  have hcheck : (∑ m : Fin 6, ∑ y : Fin 18,
      if clm10SolidMem y (fA m) && (m == fB y) then (1 : ℕ) else 0) = 17 := by decide
  rw [classicalDetSuccess_def]
  have hrew : (∑ m : Fin 6, clm10UniformPrior m *
      ∑ y : Fin 18, clm10Channel (fA m) y * (if m = fB y then 1 else 0)) =
      (18 : ℝ)⁻¹ * ((∑ m : Fin 6, ∑ y : Fin 18,
        if clm10SolidMem y (fA m) && (m == fB y) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [clm10UniformPrior, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : clm10SolidMem y (fA m) <;> by_cases hm : m = fB y <;>
      simp [clm10Channel_apply, mem_clm10SolidBasis_iff, hy, hm] <;> norm_num
  rw [hrew, hcheck]; norm_num

/-- Optimal deterministic classical one-shot success probability without CIG on `clm10Channel`
under the uniform prior equals `S_Cl^{max} = 17 / 18`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425`. -/
theorem clm10_classicalMaxSuccess_eq :
    classicalMaxSuccess clm10UniformPrior clm10Channel = 17 / 18 := by
  refine le_antisymm
    (classicalMaxSuccess_def clm10UniformPrior clm10Channel ▸ ciSup_le fun c ↦
      clm10_classicalDetSuccess_le c.1 c.2) ?_
  let fA : Fin 6 → Fin 24 := fun m ↦ ⟨4 * m.1, by omega⟩
  let fB : Fin 18 → Fin 6 := ![0, 0, 0, 5, 4, 3, 1, 1, 1, 5, 4, 3, 2, 2, 2, 0, 4, 3]
  rw [← clm10_classicalDet_witness_eq, classicalMaxSuccess_def]
  exact le_ciSup (Finite.bddAbove_range fun c : (Fin 6 → Fin 24) × (Fin 18 → Fin 6) ↦
    classicalDetSuccess clm10UniformPrior clm10Channel c.1 c.2) (fA, fB)

end CombinatorialChannel

section IdealQuantumRealization

private def clm10Scale (x : Fin 24) : ℤ := 4 / dotProduct (clm10Ray x) (clm10Ray x)

private lemma clm10Scale_mul_norm :
    ∀ x : Fin 24, clm10Scale x * dotProduct (clm10Ray x) (clm10Ray x) = 4 := by decide

private lemma clm10SolidProjSum_int :
    ∀ y : Fin 18, ∀ i j : Fin 4, let q := clm10SolidQuad y
      clm10Scale q.1 * clm10Ray q.1 i * clm10Ray q.1 j +
      clm10Scale q.2.1 * clm10Ray q.2.1 i * clm10Ray q.2.1 j +
      clm10Scale q.2.2.1 * clm10Ray q.2.2.1 i * clm10Ray q.2.2.1 j +
      clm10Scale q.2.2.2 * clm10Ray q.2.2.2 i * clm10Ray q.2.2.2 j =
        if i = j then 4 else 0 := by decide

private lemma clm10DottedProjSum_int :
    ∀ m : Fin 6, ∀ i j : Fin 4,
      let x0 : Fin 24 := ⟨4 * m.1, by omega⟩; let x1 : Fin 24 := ⟨4 * m.1 + 1, by omega⟩
      let x2 : Fin 24 := ⟨4 * m.1 + 2, by omega⟩; let x3 : Fin 24 := ⟨4 * m.1 + 3, by omega⟩
      clm10Scale x0 * clm10Ray x0 i * clm10Ray x0 j +
      clm10Scale x1 * clm10Ray x1 i * clm10Ray x1 j +
      clm10Scale x2 * clm10Ray x2 i * clm10Ray x2 j +
      clm10Scale x3 * clm10Ray x3 i * clm10Ray x3 j = if i = j then 4 else 0 := by decide

/-- Exact rational rank-1 projector `|r_x⟩⟨r_x| / ‖r_x‖^2` on `ℂ^4` for each Peres ray `x`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425`. -/
noncomputable def clm10Proj (x : Fin 24) : Matrix (Fin 4) (Fin 4) ℂ :=
  (((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ)⁻¹) •
    Matrix.of fun i j ↦ (clm10Ray x i : ℂ) * (clm10Ray x j : ℂ)

lemma clm10Proj_def (x : Fin 24) :
    clm10Proj x = (((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ)⁻¹) •
      Matrix.of fun i j ↦ (clm10Ray x i : ℂ) * (clm10Ray x j : ℂ) := by rfl

lemma clm10Proj_apply (x : Fin 24) (i j : Fin 4) :
    clm10Proj x i j =
      (((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ)⁻¹) *
        ((clm10Ray x i : ℂ) * (clm10Ray x j : ℂ)) := by rfl

private lemma clm10Proj_scale_apply (x : Fin 24) (i j : Fin 4) :
    (4 : ℂ) * clm10Proj x i j = ((clm10Scale x * clm10Ray x i * clm10Ray x j : ℤ) : ℂ) := by
  have hn : ((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (clm10_dotProduct_self_pos x).ne'
  have hs : (clm10Scale x : ℂ) * ((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ) = 4 := by
    exact_mod_cast clm10Scale_mul_norm x
  rw [clm10Proj_apply, ← hs]; push_cast; field_simp [hn]

private lemma sum4_clm10Proj_eq_one {x0 x1 x2 x3 : Fin 24}
    (hint : ∀ i j : Fin 4,
      clm10Scale x0 * clm10Ray x0 i * clm10Ray x0 j +
      clm10Scale x1 * clm10Ray x1 i * clm10Ray x1 j +
      clm10Scale x2 * clm10Ray x2 i * clm10Ray x2 j +
      clm10Scale x3 * clm10Ray x3 i * clm10Ray x3 j = if i = j then 4 else 0) :
    clm10Proj x0 + clm10Proj x1 + clm10Proj x2 + clm10Proj x3 = 1 := by
  ext i j; apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  simp only [Matrix.add_apply, mul_add, clm10Proj_scale_apply]
  have hcast :
      ((clm10Scale x0 * clm10Ray x0 i * clm10Ray x0 j +
        clm10Scale x1 * clm10Ray x1 i * clm10Ray x1 j +
        clm10Scale x2 * clm10Ray x2 i * clm10Ray x2 j +
        clm10Scale x3 * clm10Ray x3 i * clm10Ray x3 j : ℤ) : ℂ) =
      ((if i = j then (4 : ℤ) else 0 : ℤ) : ℂ) := by
    exact_mod_cast hint i j
  rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add, hcast]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Each `clm10Proj x` is Hermitian. -/
theorem clm10Proj_isHermitian (x : Fin 24) : (clm10Proj x).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, clm10Proj_apply, Complex.star_def, map_mul, map_inv₀,
    map_intCast]; ring

/-- Each `clm10Proj x` is positive semidefinite. -/
theorem clm10Proj_posSemidef (x : Fin 24) : (clm10Proj x).PosSemidef := by
  let w : Matrix (Fin 4) Unit ℂ := Matrix.of fun i _ ↦ (clm10Ray x i : ℂ)
  have hnorm : (0 : ℝ) < ((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℝ) := by
    exact_mod_cast clm10_dotProduct_self_pos x
  have hsmul : clm10Proj x = (((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℝ)⁻¹) • (w * wᴴ) := by
    ext i j; simp [clm10Proj_apply, Complex.real_smul, Matrix.mul_apply, w]
  exact hsmul ▸ (posSemidef_self_mul_conjTranspose w).smul (by positivity)

/-- Multiplication formula `P_x * P_{x'} = ((r_x · r_{x'}) / (‖r_x‖^2 ‖r_{x'}‖^2)) • ...`. -/
lemma clm10Proj_mul_apply (x x' : Fin 24) (i j : Fin 4) :
    (clm10Proj x * clm10Proj x') i j =
      ((((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ)⁻¹) *
        (((dotProduct (clm10Ray x') (clm10Ray x') : ℤ) : ℂ)⁻¹)) *
        ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℂ) *
        ((clm10Ray x i : ℂ) * (clm10Ray x' j : ℂ)) := by
  rw [Matrix.mul_apply]; simp_rw [clm10Proj_apply]
  have hd : ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℂ) =
      ∑ k : Fin 4, (clm10Ray x k : ℂ) * (clm10Ray x' k : ℂ) := by simp [dotProduct]
  rw [hd, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Each `clm10Proj x` is idempotent (`P_x * P_x = P_x`). -/
theorem clm10Proj_mul_self (x : Fin 24) : clm10Proj x * clm10Proj x = clm10Proj x := by
  ext i j; rw [clm10Proj_mul_apply, clm10Proj_apply]
  have hn : ((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (clm10_dotProduct_self_pos x).ne'
  field_simp [hn]

/-- Orthogonal rays produce orthogonal projectors (`P_x * P_{x'} = 0`). -/
theorem clm10Proj_mul_eq_zero_of_orthog {x x' : Fin 24}
    (hdot : dotProduct (clm10Ray x) (clm10Ray x') = 0) : clm10Proj x * clm10Proj x' = 0 := by
  ext i j; simp [clm10Proj_mul_apply, hdot]

/-- Adjacent vertices in the CLM10 confusability graph correspond to orthogonal projectors. -/
theorem clm10Proj_mul_eq_zero_of_adj {x x' : Fin 24}
    (hadj : (confusabilityGraph clm10Channel).Adj x x') : clm10Proj x * clm10Proj x' = 0 :=
  clm10Proj_mul_eq_zero_of_orthog ((clm10_confusability_iff_orthog x x').mp hadj).2

/-- Trace of `P_x * P_{x'}` equals `(r_x · r_{x'})^2 / (‖r_x‖^2 ‖r_{x'}‖^2)`. -/
lemma trace_clm10Proj_mul (x x' : Fin 24) :
    (clm10Proj x * clm10Proj x').trace =
      ((((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ)⁻¹) *
        (((dotProduct (clm10Ray x') (clm10Ray x') : ℤ) : ℂ)⁻¹)) *
        ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℂ) ^ 2 := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, clm10Proj_mul_apply, ← Finset.mul_sum]
  have hd : ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℂ) =
      ∑ i : Fin 4, (clm10Ray x i : ℂ) * (clm10Ray x' i : ℂ) := by simp [dotProduct]
  rw [← hd]; ring

/-- Each `clm10Proj x` has trace `1`. -/
@[simp]
theorem trace_clm10Proj (x : Fin 24) : (clm10Proj x).trace = 1 := by
  rw [← clm10Proj_mul_self x, trace_clm10Proj_mul]
  have hn : ((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (clm10_dotProduct_self_pos x).ne'
  field_simp [hn]

/-- Every solid hyperedge `clm10SolidBasis y` (`y : Fin 18`) sums to `1`. -/
theorem sum_clm10Proj_solidBasis (y : Fin 18) : ∑ x ∈ clm10SolidBasis y, clm10Proj x = 1 := by
  rw [sum_clm10SolidBasis]; exact sum4_clm10Proj_eq_one (clm10SolidProjSum_int y)

/-- Every dotted hyperedge `clm10DottedBasis m` (`m : Fin 6`) sums to `1`. -/
theorem sum_clm10Proj_dottedBasis (m : Fin 6) : ∑ x ∈ clm10DottedBasis m, clm10Proj x = 1 := by
  rw [sum_clm10DottedBasis]; exact sum4_clm10Proj_eq_one (clm10DottedProjSum_int m)

private noncomputable def clm10BellVec : Matrix (Fin 4 × Fin 4) Unit ℂ :=
  Matrix.of fun p _ ↦ if p.1 = p.2 then ((2 : ℝ)⁻¹ : ℂ) else 0

/-- Maximally entangled 2-ququart Bell state `Φ⁺ = (1/4) ∑_{i, j} |i,i⟩⟨j,j|` on `Fin 4 × Fin 4`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425,484`. -/
noncomputable def clm10BellState : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  clm10BellVec * clm10BellVecᴴ

private lemma clm10BellState_apply (p q : Fin 4 × Fin 4) :
    clm10BellState p q = if p.1 = p.2 ∧ q.1 = q.2 then (4 : ℂ)⁻¹ else 0 := by
  dsimp [clm10BellState, clm10BellVec]; rw [Matrix.mul_apply, Fintype.sum_unique]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2, map_ofNat]; norm_num

/-- `clm10BellState` is a density matrix on `Fin 4 × Fin 4`. -/
theorem clm10BellState_isDensityMatrix : clm10BellState.IsDensityMatrix := by
  rw [isDensityMatrix_iff]; refine ⟨posSemidef_self_mul_conjTranspose clm10BellVec, ?_⟩
  rw [Matrix.trace, Fintype.sum_prod_type]; simp [clm10BellState_apply]

private lemma trace_kronecker_clm10BellState (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    ((A ⊗ₖ B) * clm10BellState).trace = (4 : ℂ)⁻¹ * ∑ i : Fin 4, ∑ j : Fin 4, A i j * B i j := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    clm10BellState_apply, mul_ite, mul_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_eq_single i₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_eq_single j₁ (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [and_self, ↓reduceIte]; ring

private lemma trace_kronecker_clm10Proj_bellState (x x' : Fin 24) :
    ((clm10Proj x ⊗ₖ clm10Proj x') * clm10BellState).trace =
      (4 : ℂ)⁻¹ * (clm10Proj x * clm10Proj x').trace := by
  rw [trace_kronecker_clm10BellState, Matrix.trace]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [clm10Proj_apply]; ring

/-- Ideal 2-ququart quantum realization for the CLM10 channel using the Peres 24 projectors
and maximally entangled state `Φ⁺`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425,484,591`. -/
noncomputable def clm10IdealQR :
    QuantumRealization (Fin 6) (Fin 24) (Fin 18) (Fin 18) (Fin 24) (Fin 4) (Fin 4) where
  state := clm10BellState
  state_density := clm10BellState_isDensityMatrix
  alicePOVM m x := if x ∈ clm10DottedBasis m then clm10Proj x else 0
  alicePOVM_isPOVM m :=
    ⟨fun x ↦ by dsimp only; split_ifs; exacts [clm10Proj_posSemidef x, .zero],
     by simp only [Finset.sum_ite_mem, Finset.univ_inter]; exact sum_clm10Proj_dottedBasis m⟩
  bobSettingProb y v := if v = y then 1 else 0
  bobSettingProb_kernel y := isProbDist_ite_eq y
  bobPOVM v x' := if x' ∈ clm10SolidBasis v then clm10Proj x' else 0
  bobPOVM_isPOVM v :=
    ⟨fun x' ↦ by dsimp only; split_ifs; exacts [clm10Proj_posSemidef x', .zero],
     by simp only [Finset.sum_ite_mem, Finset.univ_inter]; exact sum_clm10Proj_solidBasis v⟩
  decode x' _ := clm10MsgOf x'

/-- Ideal CIG factor `q(m, x, x') = Re Tr(P_x P_{x'})` induced by the Peres projectors. -/
noncomputable def clm10IdealQ (_m : Fin 6) (x x' : Fin 24) : ℝ :=
  Complex.re ((clm10Proj x * clm10Proj x').trace)

lemma clm10IdealQ_def (m : Fin 6) (x x' : Fin 24) :
    clm10IdealQ m x x' = Complex.re ((clm10Proj x * clm10Proj x').trace) := by rfl

/-- Ideal Bob guessing kernel `p(x' | y, m, x) = q(m, x, x') * δ(y ∈ Y_{x'})`. -/
noncomputable def clm10IdealBobGuess (y : Fin 18) (m : Fin 6) (x x' : Fin 24) : ℝ :=
  if 0 < clm10Channel x' y then clm10IdealQ m x x' else 0

lemma clm10IdealBobGuess_def (y : Fin 18) (m : Fin 6) (x x' : Fin 24) :
    clm10IdealBobGuess y m x x' = if 0 < clm10Channel x' y then clm10IdealQ m x x' else 0 := by rfl

lemma clm10IdealQ_eq (m : Fin 6) (x x' : Fin 24) :
    clm10IdealQ m x x' =
      ((((dotProduct (clm10Ray x) (clm10Ray x) : ℤ) : ℝ)⁻¹) *
        (((dotProduct (clm10Ray x') (clm10Ray x') : ℤ) : ℝ)⁻¹)) *
        ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℝ) ^ 2 := by
  simp only [clm10IdealQ, trace_clm10Proj_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma clm10IdealQ_nonneg (m : Fin 6) (x x' : Fin 24) : 0 ≤ clm10IdealQ m x x' := by
  rw [clm10IdealQ_eq]
  have h0 (z : Fin 24) : (0 : ℝ) ≤ (dotProduct (clm10Ray z) (clm10Ray z) : ℤ) := by
    exact_mod_cast (clm10_dotProduct_self_pos z).le
  have := h0 x; have := h0 x'; positivity

lemma clm10IdealQ_self (m : Fin 6) (x : Fin 24) : clm10IdealQ m x x = 1 := by
  rw [clm10IdealQ_def, clm10Proj_mul_self, trace_clm10Proj, Complex.one_re]

lemma clm10IdealQ_eq_zero_of_orthog {m : Fin 6} {x x' : Fin 24}
    (hdot : dotProduct (clm10Ray x) (clm10Ray x') = 0) : clm10IdealQ m x x' = 0 := by
  simp [clm10IdealQ_eq, hdot]

lemma clm10IdealQ_dotted {m : Fin 6} {x x' : Fin 24}
    (hx : x ∈ clm10DottedBasis m) (hx' : x' ∈ clm10DottedBasis m) :
    clm10IdealQ m x x' = if x = x' then 1 else 0 := by
  by_cases heq : x = x'
  · subst heq; simp [clm10IdealQ_self]
  · simp only [heq, ↓reduceIte]
    exact clm10IdealQ_eq_zero_of_orthog (clm10_dotted_orthog m x x'
      (mem_clm10DottedBasis_iff.mp hx) (mem_clm10DottedBasis_iff.mp hx') heq)

/-- `clm10IdealQ` satisfies dotted-edge normalization on `clm10Encoding`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:483-485`. -/
theorem clm10IdealQ_isNormalizedOnDotted : IsNormalizedOnDotted clm10Encoding clm10IdealQ := by
  refine isNormalizedOnDotted_iff.mpr ⟨clm10IdealQ_nonneg, fun m x hx ↦ ?_⟩
  rw [Finset.sum_eq_single x (fun x' _ hne ↦ by
      by_cases hx' : x' ∈ clm10Encoding m
      · simp [hx', clm10IdealQ_dotted (mem_clm10Encoding.mp hx) (mem_clm10Encoding.mp hx'),
          hne.symm]
      · simp [hx']) (fun h ↦ absurd (Finset.mem_univ x) h)]
  simp [hx, clm10IdealQ_self]

/-- `clm10IdealBobGuess` satisfies the CIG condition on `clm10Channel`. -/
theorem clm10IdealBobGuess_isCIGKernel : IsCIGKernel clm10Channel clm10IdealBobGuess :=
  ⟨clm10IdealQ, clm10IdealBobGuess_def⟩

/-- `clm10IdealBobGuess` is a discrete Markov kernel on `Fin 24` for every `(y, m, x)`. -/
theorem clm10IdealBobGuess_kernel :
    IsDiscreteMarkovKernel
      (fun ymx : Fin 18 × Fin 6 × Fin 24 ↦ clm10IdealBobGuess ymx.1 ymx.2.1 ymx.2.2) := by
  intro ⟨y, m, x⟩
  refine isProbDist_iff.mpr ⟨fun x' ↦ ?_, ?_⟩
  · dsimp only; rw [clm10IdealBobGuess_def]
    split_ifs <;> [exact clm10IdealQ_nonneg m x x'; exact le_rfl]
  · have hterm (x' : Fin 24) : clm10IdealBobGuess y m x x' = if x' ∈ clm10SolidBasis y then
        Complex.re ((clm10Proj x * clm10Proj x').trace) else 0 := by
      rw [clm10IdealBobGuess_def, clm10IdealQ_def]
      by_cases hx' : x' ∈ clm10SolidBasis y <;> simp [clm10Channel_apply, hx']
    dsimp only; simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, sum_clm10Proj_solidBasis y,
      Matrix.mul_one, trace_clm10Proj, Complex.one_re]

/-- Alice's marginal distribution in `clm10IdealQR` is uniform (`1 / 4`) on `clm10DottedBasis m`. -/
theorem clm10IdealQR_aliceProb (m : Fin 6) (x : Fin 24) :
    clm10IdealQR.aliceProb m x = if x ∈ clm10DottedBasis m then (4 : ℝ)⁻¹ else 0 := by
  rw [QuantumRealization.aliceProb_eq_re_trace_kronecker]; dsimp only [clm10IdealQR]
  rw [trace_kronecker_clm10BellState]
  by_cases hx : x ∈ clm10DottedBasis m
  · have htr : (∑ i : Fin 4, ∑ j : Fin 4,
        clm10Proj x i j * (1 : Matrix (Fin 4) (Fin 4) ℂ) i j) = 1 := by
      have h1 (i : Fin 4) : (∑ j : Fin 4,
          clm10Proj x i j * (1 : Matrix (Fin 4) (Fin 4) ℂ) i j) = clm10Proj x i i := by
        simp [Matrix.one_apply]
      simp_rw [h1]; exact trace_clm10Proj x
    simp only [hx, ↓reduceIte, htr, mul_one]; norm_num
  · simp [hx]

/-- Alice's measurement probabilities in `clm10IdealQR` are supported on `clm10Encoding`. -/
theorem clm10IdealQR_isEncodingSupported :
    IsEncodingSupported clm10Encoding clm10IdealQR.aliceProb := fun m x hx ↦ by
  rw [clm10IdealQR_aliceProb]; simp [mem_clm10Encoding.not.mp hx]

private lemma clm10IdealQR_postProcBobPOVM (y : Fin 18) (m' : Fin 6) :
    clm10IdealQR.postProcBobPOVM y m' = ∑ x' : Fin 24,
      if m' = clm10MsgOf x' then (if x' ∈ clm10SolidBasis y then clm10Proj x' else 0) else 0 := by
  rw [QuantumRealization.postProcBobPOVM_apply]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [QuantumRealization.effectiveBobPOVM_apply]; dsimp only [clm10IdealQR]
  rw [Finset.sum_eq_single y (fun _ _ hv ↦ by simp [hv]) (fun h ↦ absurd (Finset.mem_univ y) h)]
  simp only [↓reduceIte, one_smul]; by_cases hm : clm10MsgOf x' = m' <;> simp [hm, Ne.symm]

/-- Exact joint behavior of `clm10IdealQR` in terms of `aliceProb` and `clm10IdealBobGuess`. -/
theorem clm10IdealQR_jointProb_eq (m : Fin 6) (y : Fin 18) (x : Fin 24) (m' : Fin 6) :
    clm10IdealQR.jointProb m y x m' = ∑ x' : Fin 24, if m' = clm10MsgOf x' then
      clm10IdealQR.aliceProb m x * clm10IdealBobGuess y m x x' else 0 := by
  rw [QuantumRealization.jointProb_apply, clm10IdealQR_postProcBobPOVM]
  have hkron : (clm10IdealQR.alicePOVM m x ⊗ₖ ∑ x' : Fin 24,
      if m' = clm10MsgOf x' then (if x' ∈ clm10SolidBasis y then clm10Proj x' else 0) else 0) =
      ∑ x' : Fin 24, (clm10IdealQR.alicePOVM m x ⊗ₖ if m' = clm10MsgOf x' then
        (if x' ∈ clm10SolidBasis y then clm10Proj x' else 0) else 0) := by
    ext ⟨i, k⟩ ⟨j, r⟩; simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hkron, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [clm10IdealQR_aliceProb, clm10IdealBobGuess_def]; dsimp only [clm10IdealQR]
  by_cases hm : m' = clm10MsgOf x' <;> by_cases hx : x ∈ clm10DottedBasis m <;>
    by_cases hx' : x' ∈ clm10SolidBasis y
  · simp only [hm, hx, hx', clm10Channel_apply, ↓reduceIte, show (0 : ℝ) < (3 : ℝ)⁻¹ by norm_num]
    rw [trace_kronecker_clm10Proj_bellState, clm10IdealQ_def,
      show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  all_goals simp [hm, hx, hx', clm10Channel_apply]

/-- On Alice's encoding support `x ∈ clm10DottedBasis m`, Bob's conditional guess distribution
`clm10IdealQR.bobGuessProb` agrees with coarse-graining `clm10IdealBobGuess` via `clm10MsgOf`. -/
theorem clm10IdealQR_bobGuessProb_eq {m : Fin 6} {x : Fin 24} (hx : x ∈ clm10DottedBasis m)
    (y : Fin 18) (m' : Fin 6) :
    clm10IdealQR.bobGuessProb y m x m' =
      ∑ x' : Fin 24, if m' = clm10MsgOf x' then clm10IdealBobGuess y m x x' else 0 := by
  have ha : clm10IdealQR.aliceProb m x = (4 : ℝ)⁻¹ := by rw [clm10IdealQR_aliceProb]; simp [hx]
  have hne : (4 : ℝ)⁻¹ ≠ 0 := by norm_num
  rw [QuantumRealization.bobGuessProb_apply]
  simp only [ha, hne, ↓reduceIte, clm10IdealQR_jointProb_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  by_cases hm : m' = clm10MsgOf x' <;> simp [hm, mul_div_cancel_left₀ _ hne]

/-- Source-measurement correlation `Corr = 1` for `clm10IdealQR`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:591,845`. -/
theorem clm10IdealQR_corrValue_eq_one :
    corrValue clm10UniformPrior clm10Encoding clm10IdealQR.aliceProb clm10IdealQ = 1 := by
  rw [corrValue_def]
  have hm (m : Fin 6) : ∑ x : Fin 24, (clm10Encoding m).indicator
      (fun x ↦ clm10IdealQR.aliceProb m x * clm10IdealQ m x x) x = 1 := by
    have hterm (x : Fin 24) : (clm10Encoding m).indicator
        (fun x ↦ clm10IdealQR.aliceProb m x * clm10IdealQ m x x) x =
        if x ∈ clm10DottedBasis m then (4 : ℝ)⁻¹ else 0 := by
      by_cases hx : x ∈ clm10DottedBasis m
      · rw [Set.indicator_of_mem (mem_clm10Encoding.mpr hx), clm10IdealQR_aliceProb,
          clm10IdealQ_self]; simp [hx]
      · simp [hx]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, sum_clm10DottedBasis]; norm_num
  simp_rw [hm, mul_one, clm10UniformPrior]; norm_num

/-- Imperfect-guessing contribution `S_imperf = 0` for `clm10IdealQR`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:591,845`. -/
theorem clm10IdealQR_sImperf_eq_zero :
    sImperf clm10UniformPrior clm10Channel clm10Encoding
      clm10IdealQR.aliceProb clm10IdealQ = 0 := by
  rw [sImperf_def]
  refine Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ ↦ ?_)
  by_cases hx : x ∈ clm10DottedBasis m
  · simp only [mem_clm10Encoding.mpr hx, Set.indicator_of_mem]
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    by_cases hx'' : x' ∈ clm10DottedBasis m
    · by_cases heq : x = x' <;> simp [hx'', heq, clm10IdealQ_dotted hx hx'']
    · simp [hx'']
  · simp [hx]

/-- Guessing success probability `S = 1` for `clm10IdealQR` (`guessingSuccess`).
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:591,845`. -/
theorem clm10IdealQR_guessingSuccess_eq_one :
    guessingSuccess clm10UniformPrior clm10Channel clm10Encoding
      clm10IdealQR.aliceProb clm10IdealBobGuess = 1 := by
  rw [cig_success_eq_add clm10UniformPrior clm10Channel_kernel
    clm10IdealQR_isEncodingSupported clm10IdealBobGuess_def,
    clm10IdealQR_corrValue_eq_one, clm10IdealQR_sImperf_eq_zero, add_zero]

/-- One-shot communication success probability `S = 1` for `clm10IdealQR` across the `6`-message
CLM10 channel (`oneShotSuccess`), strictly beating `S_Cl^{max} = 17 / 18`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425,484,591`. -/
theorem clm10IdealQR_oneShotSuccess_eq_one :
    oneShotSuccess (clm10IdealQR.toProtocolData clm10UniformPrior clm10UniformPrior_isProbDist
      clm10Channel clm10Channel_kernel) = 1 := by
  rw [QuantumRealization.oneShotSuccess_toProtocolData]
  suffices h : (∑ m : Fin 6, clm10UniformPrior m * ∑ x : Fin 24, ∑ y : Fin 18, clm10Channel x y *
      ∑ m' : Fin 6, clm10IdealQR.jointProb m y x m' * (if m = m' then 1 else 0)) =
      guessingSuccess clm10UniformPrior clm10Channel clm10Encoding
        clm10IdealQR.aliceProb clm10IdealBobGuess by
    rw [h, clm10IdealQR_guessingSuccess_eq_one]
  rw [guessingSuccess_def]; refine Finset.sum_congr rfl fun m _ ↦ congrArg (clm10UniformPrior m * ·)
    (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hinner : (∑ m' : Fin 6, clm10IdealQR.jointProb m y x m' * (if m = m' then 1 else 0)) =
      clm10IdealQR.aliceProb m x *
        ∑ x' : Fin 24, (clm10Encoding m).indicator (clm10IdealBobGuess y m x) x' := by
    simp_rw [clm10IdealQR_jointProb_eq, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_eq_single (clm10MsgOf x') (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hx' : x' ∈ clm10Encoding m
    · have hm : m = clm10MsgOf x' := (mem_clm10DottedBasis_iff.mp (mem_clm10Encoding.mp hx')).symm
      rw [Set.indicator_of_mem hx']; simp only [hm, ↓reduceIte, mul_one]
    · have hm : m ≠ clm10MsgOf x' := fun h ↦
        hx' (mem_clm10Encoding.mpr (mem_clm10DottedBasis_iff.mpr h.symm))
      simp [hm, hx']
  rw [hinner]; ring

/-- `clm10Channel` admits a faithful 4-dimensional KS set (`clm10Proj`) on `H(clm10Channel)`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425`. -/
theorem clm10_admitsKSSet : AdmitsKSSet (channelHypergraph clm10Channel) (Fin 4) := by
  refine ⟨clm10Proj, fun x ↦ ⟨clm10Proj_posSemidef x, clm10Proj_mul_self x⟩, ?_, ?_⟩
  · intro x x' hne hadj
    exact clm10Proj_mul_eq_zero_of_adj (confusabilityGraph_adj.mpr
      ⟨hne, confusable_iff_hypergraph_adj.mpr hadj⟩)
  · rintro _ ⟨y, rfl⟩
    refine ⟨clm10SolidBasis y, ?_, sum_clm10Proj_solidBasis y⟩
    ext x; exact mem_inputSupport_clm10Channel.symm

end IdealQuantumRealization

end Papers.arxiv_2006_00469
