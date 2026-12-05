module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Sum, "A note on the action of the
   primitive Milnor operations on the Dickson invariants", arXiv:2001.02138 (v5),
   https://arxiv.org/abs/2001.02138. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Papers.arxiv_2001_02138.DualSteenrod

import Mathlib.Data.Finset.Max

/-!
# Milnor Basis Indices and Dual Coproduct Structure Constants

This module defines the Milnor basis index sets (`MilnorExtIdx p`, `MilnorBasisIdx p`), their
topological grading (`milnorBasisDeg p`), degreewise finite enumerations
(`milnorBasisFinsetLe p`, `milnorBasisFinsetOfDeg p`), and the structure constants
`milnorCoprodCoeff p K I J` obtained by dualizing Milnor's coproduct $\psi$ on
$\mathcal{A}(p)_*$, together with degree homogeneity (`milnorCoprodCoeff_eq_zero_of_deg_ne`).

## Main declarations

* `Papers.arxiv_2001_02138.MilnorExtIdx`, `Papers.arxiv_2001_02138.MilnorBasisIdx`,
  `Papers.arxiv_2001_02138.milnorBasisDeg`, `Papers.arxiv_2001_02138.unitBasisIdx`,
  `Papers.arxiv_2001_02138.milnorBasisFinsetLe`,
  `Papers.arxiv_2001_02138.milnorBasisFinsetOfDeg`: Milnor basis index sets, topological degree,
  and degreewise finite enumerations.
* `Papers.arxiv_2001_02138.milnorCoprodCoeff`,
  `Papers.arxiv_2001_02138.milnorCoprodCoeff_eq_zero_of_deg_ne`: structure constants of
  Milnor's coproduct $\psi$ and degree homogeneity.

## Source correspondence

* `main.tex` (`arXiv:2001.02138v5`), Section 1 (lines 49–58):
  Milnor basis index sets, topological grading, and coproduct structure constants underlying the
  mod-$p$ Steenrod algebra $\mathcal{A}(p)$.
-/

@[expose] public section

namespace Papers.arxiv_2001_02138

/-! ### 1. Milnor Basis Indices and Degreewise Finiteness -/

/-- Exterior part of a Milnor basis index at prime $p$: empty when $p = 2$ (where $\tau_i$ is
replaced by polynomial $\xi_{i+1}$), and any finite subset $E \subset \mathbb{N}$ when
$p \neq 2$. -/
abbrev MilnorExtIdx (p : ℕ) : Type := { E : Finset ℕ // p = 2 → E = ∅ }

/-- Milnor basis index $(E, R)$ of $\mathcal{A}(p)$. -/
abbrev MilnorBasisIdx (p : ℕ) : Type := MilnorExtIdx p × MilnorSeq

/-- Topological degree of a Milnor basis index $(E, R)$, equal to
$\sum_{k \in E} (2 p^k - 1) + \mathrm{milnorSeqDeg}(p, R)$. -/
def milnorBasisDeg (p : ℕ) (I : MilnorBasisIdx p) : ℕ :=
  (∑ k ∈ I.1.1, (2 * p ^ k - 1)) + milnorSeqDeg p I.2

/-- Explicit unfolding of `milnorBasisDeg`. -/
theorem milnorBasisDeg_def (p : ℕ) (I : MilnorBasisIdx p) :
    milnorBasisDeg p I = (∑ k ∈ I.1.1, (2 * p ^ k - 1)) + milnorSeqDeg p I.2 := by rfl

/-- Unit Milnor basis index $(\emptyset, 0)$ of degree $0$. -/
def unitBasisIdx (p : ℕ) : MilnorBasisIdx p := (⟨∅, fun _ ↦ rfl⟩, 0)

@[simp]
theorem milnorBasisDeg_unitBasisIdx (p : ℕ) : milnorBasisDeg p (unitBasisIdx p) = 0 := by
  simp [milnorBasisDeg_def, unitBasisIdx]

private lemma ext_deg_term_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 < 2 * p ^ k - 1 := by
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega

private lemma seq_deg_term_pos {p : ℕ} (hp : p.Prime) (i : ℕ+) :
    0 < polyVarDeg p * (p ^ (i : ℕ) - 1) := by
  refine Nat.mul_pos (polyVarDeg_pos p) ?_
  have hgt : 1 < p ^ (i : ℕ) := one_lt_pow₀ hp.one_lt i.2.ne'
  omega

/-- Finite set of Milnor exponent sequences supported in `{1, ..., m}` with entries `≤ D`. -/
noncomputable def milnorSeqFinsetLe (m D : ℕ) : Finset MilnorSeq := by
  induction m with
  | zero => exact {0}
  | succ m ih =>
    exact (ih ×ˢ Finset.range (D + 1)).image fun x ↦
      x.1 + Finsupp.single (α := ℕ+) ⟨m + 1, Nat.succ_pos m⟩ x.2

private lemma mem_milnorSeqFinsetLe_of_le {p : ℕ} (hp : p.Prime) (m D : ℕ) (R : MilnorSeq)
    (hsupp : ∀ i ∈ R.support, (i : ℕ) ≤ m) (hdeg : milnorSeqDeg p R ≤ D) :
    R ∈ milnorSeqFinsetLe m D := by
  induction m generalizing R with
  | zero =>
    have hR0 : R = 0 := by
      ext i; rw [Finsupp.coe_zero, Pi.zero_apply]; by_contra hne
      exact absurd (hsupp i (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr i.2)
    simp [milnorSeqFinsetLe, hR0]
  | succ m ih =>
    let idx : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    let R' : MilnorSeq := R.erase idx
    have hdecomp : R' + Finsupp.single idx (R idx) = R := by
      rw [add_comm]; exact Finsupp.single_add_erase idx R
    have hdeg_split : milnorSeqDeg p R =
        milnorSeqDeg p R' + R idx * (polyVarDeg p * (p ^ (m + 1) - 1)) := by
      conv_lhs => rw [← hdecomp]
      rw [milnorSeqDeg_add, milnorSeqDeg_single]; rfl
    have hR_idx : R idx ≤ D := by
      have hw := seq_deg_term_pos hp idx
      have h1 : R idx * 1 ≤ R idx * (polyVarDeg p * (p ^ (m + 1) - 1)) := Nat.mul_le_mul_left _ hw
      omega
    have hsupp' : ∀ i ∈ R'.support, (i : ℕ) ≤ m := fun i hi ↦ by
      rw [Finsupp.support_erase, Finset.mem_erase] at hi
      have hle := hsupp i hi.2
      have hne : (i : ℕ) ≠ m + 1 := fun e ↦ hi.1 (Subtype.ext e)
      omega
    have hR'_deg : milnorSeqDeg p R' ≤ D := by omega
    unfold milnorSeqFinsetLe
    rw [Finset.mem_image]
    exact ⟨(R', R idx), Finset.mem_product.mpr ⟨ih R' hsupp' hR'_deg,
      Finset.mem_range.mpr (by omega)⟩, hdecomp⟩

/-- Finite bounding set of exterior Milnor indices $E$ of degree at most $D$. -/
noncomputable def milnorExtFinsetLe (p D : ℕ) : Finset (MilnorExtIdx p) :=
  if hp2 : p = 2 then
    {⟨∅, fun _ ↦ rfl⟩}
  else
    ((Finset.range (D + 1)).powerset).image fun E ↦ ⟨E, fun h ↦ absurd h hp2⟩

private lemma mem_milnorExtFinsetLe_of_le {p : ℕ} (hp : p.Prime) (D : ℕ) (E : MilnorExtIdx p)
    (hdeg : (∑ k ∈ E.1, (2 * p ^ k - 1)) ≤ D) : E ∈ milnorExtFinsetLe p D := by
  unfold milnorExtFinsetLe
  by_cases hp2 : p = 2
  · rw [dite_eq_left hp2, Finset.mem_singleton]; exact Subtype.ext (E.2 hp2)
  · rw [dite_eq_right hp2, Finset.mem_image]
    refine ⟨E.1, Finset.mem_powerset.mpr fun k hk ↦ Finset.mem_range.mpr ?_, Subtype.ext rfl⟩
    have hk_le : 2 * p ^ k - 1 ≤ ∑ j ∈ E.1, (2 * p ^ j - 1) :=
      Finset.single_le_sum (f := fun j ↦ 2 * p ^ j - 1) (fun _ _ ↦ Nat.zero_le _) hk
    have hpow : k < p ^ k := Nat.lt_pow_self hp.one_lt
    have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    omega

/-- Finite set of all Milnor basis indices $(E, R)$ of topological degree at most $D$. -/
noncomputable def milnorBasisFinsetLe (p : ℕ) (D : ℕ) :
    Finset (MilnorBasisIdx p) :=
  (milnorExtFinsetLe p D ×ˢ milnorSeqFinsetLe D D).filter fun I ↦ milnorBasisDeg p I ≤ D

@[simp]
theorem mem_milnorBasisFinsetLe (p : ℕ) [Fact p.Prime] (D : ℕ) (I : MilnorBasisIdx p) :
    I ∈ milnorBasisFinsetLe p D ↔ milnorBasisDeg p I ≤ D := by
  have hp : p.Prime := Fact.out
  unfold milnorBasisFinsetLe
  rw [Finset.mem_filter, Finset.mem_product]
  refine ⟨fun h ↦ h.2, fun hD ↦ ⟨⟨?_, ?_⟩, hD⟩⟩
  · exact mem_milnorExtFinsetLe_of_le hp D I.1 (by rw [milnorBasisDeg_def] at hD; omega)
  · refine mem_milnorSeqFinsetLe_of_le hp D D I.2 (fun i hi ↦ ?_)
      (by rw [milnorBasisDeg_def] at hD; omega)
    have hri : 1 ≤ I.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle_sum : I.2 i * (polyVarDeg p * (p ^ (i : ℕ) - 1)) ≤ milnorSeqDeg p I.2 := by
      rw [milnorSeqDeg_def, Finsupp.sum]
      exact Finset.single_le_sum (f := fun j ↦ I.2 j * (polyVarDeg p * (p ^ (j : ℕ) - 1)))
        (fun _ _ ↦ Nat.zero_le _) hi
    have hpow : (i : ℕ) + 1 ≤ p ^ (i : ℕ) := by
      have hlt : (i : ℕ) < p ^ (i : ℕ) := Nat.lt_pow_self hp.one_lt; omega
    have hw : (i : ℕ) ≤ I.2 i * (polyVarDeg p * (p ^ (i : ℕ) - 1)) := by
      have hpv := polyVarDeg_pos p
      calc (i : ℕ) ≤ 1 * (1 * (p ^ (i : ℕ) - 1)) := by omega
        _ ≤ I.2 i * (polyVarDeg p * (p ^ (i : ℕ) - 1)) :=
          Nat.mul_le_mul hri (Nat.mul_le_mul hpv (Nat.le_refl _))
    rw [milnorBasisDeg_def] at hD; omega

/-- Finite set of all Milnor basis indices $(E, R)$ of exact topological degree $D$. -/
noncomputable def milnorBasisFinsetOfDeg (p : ℕ) (D : ℕ) :
    Finset (MilnorBasisIdx p) :=
  (milnorBasisFinsetLe p D).filter fun I ↦ milnorBasisDeg p I = D

@[simp]
theorem mem_milnorBasisFinsetOfDeg (p : ℕ) [Fact p.Prime] (D : ℕ) (I : MilnorBasisIdx p) :
    I ∈ milnorBasisFinsetOfDeg p D ↔ milnorBasisDeg p I = D := by
  unfold milnorBasisFinsetOfDeg
  rw [Finset.mem_filter, mem_milnorBasisFinsetLe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

@[simp]
theorem milnorBasisDeg_eq_zero_iff (p : ℕ) [Fact p.Prime] (I : MilnorBasisIdx p) :
    milnorBasisDeg p I = 0 ↔ I = unitBasisIdx p := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ milnorBasisDeg_unitBasisIdx p⟩
  rw [milnorBasisDeg_def] at h
  have h1 : ∑ k ∈ I.1.1, (2 * p ^ k - 1) = 0 := by omega
  have h2 : milnorSeqDeg p I.2 = 0 := by omega
  refine Prod.ext (Subtype.ext (Finset.eq_empty_of_forall_notMem fun k hk ↦ ?_)) ?_
  · have hpos := ext_deg_term_pos hp k
    have hle := Finset.single_le_sum (f := fun j ↦ 2 * p ^ j - 1) (fun _ _ ↦ Nat.zero_le _) hk
    omega
  · ext i
    change I.2 i = 0
    by_contra hne
    have hmem : i ∈ I.2.support := Finsupp.mem_support_iff.mpr hne
    have hpos : 0 < I.2 i * (polyVarDeg p * (p ^ (i : ℕ) - 1)) :=
      Nat.mul_pos (Nat.pos_of_ne_zero hne) (seq_deg_term_pos hp i)
    rw [milnorSeqDeg_def, Finsupp.sum] at h2
    have hle := Finset.single_le_sum (f := fun j ↦ I.2 j * (polyVarDeg p * (p ^ (j : ℕ) - 1)))
      (fun _ _ ↦ Nat.zero_le _) hmem
    omega

/-! ### 2. Dualizing Milnor's Coproduct to Basis Structure Constants -/

/-- The dual Milnor monomial basis element $\tau^E \xi^R \in \mathcal{A}(p)_*$. -/
noncomputable def dualBasisElem (p : ℕ) (I : MilnorBasisIdx p) : DualSteenrodCoalg p :=
  ExtAlg.single I.1.1 (MvPolynomial.monomial I.2 1)

theorem dualBasisElem_def (p : ℕ) (I : MilnorBasisIdx p) :
    dualBasisElem p I = ExtAlg.single I.1.1 (MvPolynomial.monomial I.2 1) := rfl

/-- Left order-embedding
$\mathbb{N} \hookrightarrow \mathbb{N} \oplus_{\mathrm{lex}} \mathbb{N}$. -/
def embInlLex : ℕ ↪ ℕ ⊕ₗ ℕ :=
  ⟨fun k ↦ toLex (Sum.inl k : ℕ ⊕ ℕ), fun _ _ h ↦ Sum.inl.inj (ofLex.injective h)⟩

/-- Right order-embedding
$\mathbb{N} \hookrightarrow \mathbb{N} \oplus_{\mathrm{lex}} \mathbb{N}$. -/
def embInrLex : ℕ ↪ ℕ ⊕ₗ ℕ :=
  ⟨fun k ↦ toLex (Sum.inr k : ℕ ⊕ ℕ), fun _ _ h ↦ Sum.inr.inj (ofLex.injective h)⟩

@[simp, grind =]
theorem embInlLex_apply (k : ℕ) : embInlLex k = toLex (Sum.inl k : ℕ ⊕ ℕ) := rfl

@[simp, grind =]
theorem embInrLex_apply (k : ℕ) : embInrLex k = toLex (Sum.inr k : ℕ ⊕ ℕ) := rfl

lemma strictMono_embInlLex : StrictMono embInlLex := fun _ _ h ↦
  Sum.Lex.inl_lt_inl_iff.mpr h

lemma strictMono_embInrLex : StrictMono embInrLex := fun _ _ h ↦
  Sum.Lex.inr_lt_inr_iff.mpr h

/-- Disjoint union of two exterior index sets inside
$\mathbb{N} \oplus_{\mathrm{lex}} \mathbb{N}$. -/
noncomputable def pairFinset (E F : Finset ℕ) : Finset (ℕ ⊕ₗ ℕ) :=
  E.map embInlLex ∪ F.map embInrLex

theorem pairFinset_def (E F : Finset ℕ) :
    pairFinset E F = E.map embInlLex ∪ F.map embInrLex := rfl

lemma pairFinset_inj {E₁ F₁ E₂ F₂ : Finset ℕ}
    (h : pairFinset E₁ F₁ = pairFinset E₂ F₂) : E₁ = E₂ ∧ F₁ = F₂ := by
  constructor <;> ext k
  · have hk := Finset.ext_iff.mp h (embInlLex k)
    simp only [pairFinset, Finset.mem_union, Finset.mem_map] at hk
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rcases hk.mp (Or.inl ⟨k, h1, rfl⟩) with ⟨a, ha, hae⟩ | ⟨b, _, hbe⟩
      · exact (embInlLex.injective hae) ▸ ha
      · cases ofLex.injective hbe
    · rcases hk.mpr (Or.inl ⟨k, h2, rfl⟩) with ⟨a, ha, hae⟩ | ⟨b, _, hbe⟩
      · exact (embInlLex.injective hae) ▸ ha
      · cases ofLex.injective hbe
  · have hk := Finset.ext_iff.mp h (embInrLex k)
    simp only [pairFinset, Finset.mem_union, Finset.mem_map] at hk
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rcases hk.mp (Or.inr ⟨k, h1, rfl⟩) with ⟨a, _, hae⟩ | ⟨b, hb, hbe⟩
      · cases ofLex.injective hae
      · exact (embInrLex.injective hbe) ▸ hb
    · rcases hk.mpr (Or.inr ⟨k, h2, rfl⟩) with ⟨a, _, hae⟩ | ⟨b, hb, hbe⟩
      · cases ofLex.injective hae
      · exact (embInrLex.injective hbe) ▸ hb

/-- Direct-sum pairing of two Milnor exponent sequences in
$\mathbb{N}_+ \oplus \mathbb{N}_+ \to_0 \mathbb{N}$. -/
noncomputable def pairSeq (R S : MilnorSeq) : ℕ+ ⊕ ℕ+ →₀ ℕ :=
  Finsupp.sumElim R S

theorem pairSeq_def (R S : MilnorSeq) :
    pairSeq R S = Finsupp.sumElim R S := rfl

lemma pairSeq_inj {R₁ S₁ R₂ S₂ : MilnorSeq} (h : pairSeq R₁ S₁ = pairSeq R₂ S₂) :
    R₁ = R₂ ∧ S₁ = S₂ :=
  ⟨by ext i; exact DFunLike.congr_fun h (Sum.inl i),
    by ext i; exact DFunLike.congr_fun h (Sum.inr i)⟩

/-- Structure constant $\langle \psi(\tau^E \xi^R), \tau^{E_1}\xi^{R_1} \otimes
\tau^{E_2}\xi^{R_2}\rangle \in \mathbb{F}_p$ of Milnor's coproduct. -/
noncomputable def milnorCoprodCoeff (p : ℕ) (K I J : MilnorBasisIdx p) : ZMod p :=
  ((milnorCoprod p (dualBasisElem p K)).coeff (pairFinset I.1.1 J.1.1)).coeff (pairSeq I.2 J.2)

theorem milnorCoprodCoeff_def (p : ℕ) (K I J : MilnorBasisIdx p) :
    milnorCoprodCoeff p K I J =
      ((milnorCoprod p (dualBasisElem p K)).coeff (pairFinset I.1.1 J.1.1)).coeff
        (pairSeq I.2 J.2) := rfl

/-- Total topological degree of a basis tensor `(EF, RS)` in
$\mathcal{A}(p)_* \otimes \mathcal{A}(p)_*$. -/
noncomputable def tensor2Deg (p : ℕ) (EF : Finset (ℕ ⊕ₗ ℕ)) (RS : ℕ+ ⊕ ℕ+ →₀ ℕ) : ℕ :=
  (∑ s ∈ EF, match ofLex s with | Sum.inl k => 2 * p ^ k - 1 | Sum.inr k => 2 * p ^ k - 1) +
    RS.sum fun s r ↦ match s with
      | Sum.inl i => r * (polyVarDeg p * (p ^ (i : ℕ) - 1))
      | Sum.inr i => r * (polyVarDeg p * (p ^ (i : ℕ) - 1))

lemma tensor2Deg_pair (p : ℕ) (I J : MilnorBasisIdx p) :
    tensor2Deg p (pairFinset I.1.1 J.1.1) (pairSeq I.2 J.2) =
      milnorBasisDeg p I + milnorBasisDeg p J := by
  unfold tensor2Deg pairFinset pairSeq
  have hdisj : Disjoint (I.1.1.map embInlLex) (J.1.1.map embInrLex) := by
    rw [Finset.disjoint_left]; intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, _, hb⟩
    cases ofLex.injective hb
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, Finsupp.sum_sumElim,
    milnorBasisDeg_def, milnorBasisDeg_def, milnorSeqDeg_def, milnorSeqDeg_def]
  have hL : (∑ x ∈ I.1.1, match ofLex (embInlLex x) with
      | Sum.inl k => 2 * p ^ k - 1 | Sum.inr k => 2 * p ^ k - 1) =
      ∑ k ∈ I.1.1, (2 * p ^ k - 1) := Finset.sum_congr rfl fun _ _ ↦ rfl
  have hR : (∑ x ∈ J.1.1, match ofLex (embInrLex x) with
      | Sum.inl k => 2 * p ^ k - 1 | Sum.inr k => 2 * p ^ k - 1) =
      ∑ k ∈ J.1.1, (2 * p ^ k - 1) := Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hL, hR]
  change _ + ((Finsupp.sum I.2 fun i r ↦ r * (polyVarDeg p * (p ^ (i : ℕ) - 1))) +
    Finsupp.sum J.2 fun i r ↦ r * (polyVarDeg p * (p ^ (i : ℕ) - 1))) = _
  omega

/-- Predicate asserting that every nonzero term of `x : DualSteenrodTensor2 p` has degree `D`. -/
def Tensor2Homogeneous (p D : ℕ) (x : DualSteenrodTensor2 p) : Prop :=
  ∀ EF ∈ x.coeff.support, ∀ RS ∈ (x.coeff EF).support, tensor2Deg p EF RS = D

private lemma tensor2Homogeneous_zero (p D : ℕ) :
    Tensor2Homogeneous p D (0 : DualSteenrodTensor2 p) := by simp [Tensor2Homogeneous]

private lemma tensor2Homogeneous_single_empty_monomial (p : ℕ) (RS : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    Tensor2Homogeneous p (tensor2Deg p ∅ RS)
      (algebraMap (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (DualSteenrodTensor2 p)
        (MvPolynomial.monomial RS 1)) := by
  rw [ExtAlg.algebraMap_apply]
  intro EF hEF RS' hRS'
  have hEF0 : EF = ∅ := by
    by_contra hne
    rw [ExtAlg.coeff_single, Finsupp.mem_support_iff,
      Finsupp.single_eq_of_ne' (Ne.symm hne)] at hEF
    exact hEF rfl
  subst hEF0
  rw [ExtAlg.coeff_single, Finsupp.single_eq_same, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_monomial] at hRS'
  split_ifs at hRS' with heq
  · subst heq; rfl
  · exact False.elim (hRS' rfl)

private lemma tensor2Homogeneous_one (p : ℕ) :
    Tensor2Homogeneous p 0 (1 : DualSteenrodTensor2 p) := by
  have h := tensor2Homogeneous_single_empty_monomial p 0
  simpa [tensor2Deg] using h

private lemma tensor2Homogeneous_add {p D : ℕ} {x y : DualSteenrodTensor2 p}
    (hx : Tensor2Homogeneous p D x) (hy : Tensor2Homogeneous p D y) :
    Tensor2Homogeneous p D (x + y) := by
  intro EF hEF RS hRS
  rw [ExtAlg.coeff_add] at hEF hRS
  rcases Finset.mem_union.mp (Finsupp.support_add hEF) with hEFx | hEFy
  · rw [Finsupp.add_apply] at hRS
    rcases Finset.mem_union.mp (MvPolynomial.support_add (p := x.coeff EF) hRS) with hRSx | hRSy
    · exact hx EF hEFx RS hRSx
    · exact hy EF (Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hRSy) RS hRSy
  · rw [Finsupp.add_apply] at hRS
    rcases Finset.mem_union.mp (MvPolynomial.support_add (p := x.coeff EF) hRS) with hRSx | hRSy
    · exact hx EF (Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hRSx) RS hRSx
    · exact hy EF hEFy RS hRSy

private lemma tensor2Homogeneous_sum {p D : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → DualSteenrodTensor2 p) (hg : ∀ i ∈ s, Tensor2Homogeneous p D (g i)) :
    Tensor2Homogeneous p D (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor2Homogeneous_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact tensor2Homogeneous_add (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma tensor2Deg_add_seq (p : ℕ) (EF : Finset (ℕ ⊕ₗ ℕ)) (RS₁ RS₂ : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    tensor2Deg p EF (RS₁ + RS₂) = tensor2Deg p EF RS₁ + tensor2Deg p ∅ RS₂ := by
  let w : ℕ+ ⊕ ℕ+ → ℕ := fun s ↦ match s with
    | Sum.inl i => polyVarDeg p * (p ^ (i : ℕ) - 1)
    | Sum.inr i => polyVarDeg p * (p ^ (i : ℕ) - 1)
  have heq : ∀ E R, tensor2Deg p E R =
      (∑ s ∈ E, match ofLex s with | Sum.inl k => 2 * p ^ k - 1 | Sum.inr k => 2 * p ^ k - 1) +
        Finsupp.weight w R := fun E R ↦ by
    unfold tensor2Deg Finsupp.weight
    congr 1; refine Finsupp.sum_congr fun s _ ↦ ?_; cases s <;> rfl
  rw [heq, heq, heq, map_add]; simp [add_assoc]

private lemma tensor2Deg_union_disj (p : ℕ) {E F : Finset (ℕ ⊕ₗ ℕ)} (h : Disjoint E F)
    (R S : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    tensor2Deg p (E ∪ F) (R + S) = tensor2Deg p E R + tensor2Deg p F S := by
  rw [tensor2Deg_add_seq]; unfold tensor2Deg; rw [Finset.sum_union h]; simp; omega

private lemma tensor2Homogeneous_mul {p D₁ D₂ : ℕ} {x y : DualSteenrodTensor2 p}
    (hx : Tensor2Homogeneous p D₁ x) (hy : Tensor2Homogeneous p D₂ y) :
    Tensor2Homogeneous p (D₁ + D₂) (x * y) := by
  intro EF hEF RS hRS
  have hxy : x * y = ∑ E ∈ x.coeff.support, ∑ F ∈ y.coeff.support,
      ExtAlg.single E (x.coeff E) * ExtAlg.single F (y.coeff F) := by
    conv_lhs => rw [ExtAlg.eq_sum_single x, ExtAlg.eq_sum_single y]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hne : ((x * y).coeff EF).coeff RS ≠ 0 := MvPolynomial.mem_support_iff.mp hRS
  rw [hxy, ExtAlg.coeff_sum, Finset.sum_apply', MvPolynomial.coeff_sum] at hne
  obtain ⟨E, hE, hneE⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [ExtAlg.coeff_sum, Finset.sum_apply', MvPolynomial.coeff_sum] at hneE
  obtain ⟨F, hF, hneEF⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneE
  have hprod : (ExtAlg.single E (x.coeff E) * ExtAlg.single F (y.coeff F)).coeff EF =
      if Disjoint E F ∧ E ∪ F = EF then
        (-1 : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) ^ ((E ×ˢ F).filter fun q ↦ q.2 < q.1).card *
          (x.coeff E * y.coeff F)
      else 0 := by
    change ((Finsupp.single E (x.coeff E)).sum fun S r ↦
      (Finsupp.single F (y.coeff F)).sum fun T s ↦
        if Disjoint S T then ExtAlg.single (S ∪ T) _ else 0).coeff EF = _
    rw [Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by split_ifs <;> simp)]
    by_cases hd : Disjoint E F
    · rw [ite_eq_left hd, ExtAlg.coeff_single]
      by_cases hu : E ∪ F = EF
      · subst hu; simp [hd]
      · rw [Finsupp.single_eq_of_ne' hu, ite_eq_right (fun h ↦ hu h.2)]
    · rw [ite_eq_right hd, ExtAlg.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        ite_eq_right (fun h ↦ hd h.1)]
  rw [hprod] at hneEF
  split_ifs at hneEF with hcond
  · rcases hcond with ⟨hdisj, rfl⟩
    have hsign : ∃ ε : ZMod p,
        (-1 : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) ^ ((E ×ˢ F).filter fun q ↦ q.2 < q.1).card =
          MvPolynomial.C ε :=
      ⟨(-1 : ZMod p) ^ ((E ×ˢ F).filter fun q ↦ q.2 < q.1).card, by simp⟩
    rcases hsign with ⟨ε, hε⟩
    rw [hε, MvPolynomial.coeff_C_mul] at hneEF
    have hmul_ne : (x.coeff E * y.coeff F).coeff RS ≠ 0 := right_ne_zero_of_mul hneEF
    rw [MvPolynomial.coeff_mul] at hmul_ne
    obtain ⟨⟨R, S⟩, hmem_anti, hRS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul_ne
    rw [Finset.mem_antidiagonal] at hmem_anti
    subst hmem_anti
    rw [tensor2Deg_union_disj p hdisj R S,
      hx E hE R (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hRS_ne)),
      hy F hF S (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hRS_ne))]
  · simp at hneEF

private lemma tensor2Homogeneous_pow {p D : ℕ} {x : DualSteenrodTensor2 p}
    (hx : Tensor2Homogeneous p D x) (n : ℕ) :
    Tensor2Homogeneous p (n * D) (x ^ n) := by
  induction n with
  | zero => rw [Nat.zero_mul, pow_zero]; exact tensor2Homogeneous_one p
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact tensor2Homogeneous_mul ih hx

private lemma tensor2Homogeneous_algebraMap_xi {p : ℕ} (hp : p.Prime) (m j : ℕ) :
    Tensor2Homogeneous p (polyVarDeg p * (p ^ (m + j) - p ^ j))
      (algebraMap (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (DualSteenrodTensor2 p)
        (MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p m) ^ (p ^ j))) := by
  by_cases hm : 0 < m
  · rw [xiPoly_of_pos p hm]; let idx : ℕ+ := ⟨m, hm⟩
    change Tensor2Homogeneous p _
      (algebraMap _ _ (MvPolynomial.rename Sum.inl (MvPolynomial.X idx) ^ (p ^ j)))
    rw [MvPolynomial.rename_X, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
    have hd : tensor2Deg p ∅ ((p ^ j) • Finsupp.single (Sum.inl idx) 1) =
        polyVarDeg p * (p ^ (m + j) - p ^ j) := by
      simp only [tensor2Deg, Finset.sum_empty, zero_add]
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      calc p ^ j * (polyVarDeg p * (p ^ m - 1))
          = polyVarDeg p * ((p ^ m - 1) * p ^ j) := by ring
        _ = polyVarDeg p * (p ^ m * p ^ j - 1 * p ^ j) := by rw [Nat.sub_mul]
        _ = polyVarDeg p * (p ^ (m + j) - p ^ j) := by rw [← pow_add, one_mul]
    rw [← hd]; exact tensor2Homogeneous_single_empty_monomial p _
  · obtain rfl : m = 0 := by omega
    rw [zero_add, Nat.sub_self, mul_zero, xiPoly_zero, map_one, one_pow, map_one]
    exact tensor2Homogeneous_one p

private lemma tensor2Homogeneous_algebraMap_xi_inr (p j : ℕ) :
    Tensor2Homogeneous p (polyVarDeg p * (p ^ j - 1))
      (algebraMap (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) (DualSteenrodTensor2 p)
        (MvPolynomial.rename (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) (xiPoly p j))) := by
  by_cases hj : 0 < j
  · rw [xiPoly_of_pos p hj]; let idx : ℕ+ := ⟨j, hj⟩
    change Tensor2Homogeneous p _
      (algebraMap _ _ (MvPolynomial.rename Sum.inr (MvPolynomial.X idx)))
    rw [MvPolynomial.rename_X, MvPolynomial.X]
    have hd : tensor2Deg p ∅ (Finsupp.single (Sum.inr idx) 1) = polyVarDeg p * (p ^ j - 1) := by
      simp [tensor2Deg, Finsupp.sum_single_index, idx]
    rw [← hd]; exact tensor2Homogeneous_single_empty_monomial p _
  · obtain rfl : j = 0 := by omega
    rw [pow_zero, Nat.sub_self, mul_zero, xiPoly_zero, map_one, map_one]
    exact tensor2Homogeneous_one p

private lemma tensor2Homogeneous_coprod_xi {p : ℕ} (hp : p.Prime) (i : ℕ+) :
    Tensor2Homogeneous p (polyVarDeg p * (p ^ (i : ℕ) - 1))
      (algebraMap _ (DualSteenrodTensor2 p) (milnorCoprodPoly p (MvPolynomial.X i))) := by
  rw [← xiPoly_coe_pnat p i, milnorCoprodPoly_xiPoly, map_sum]
  refine tensor2Homogeneous_sum _ _ fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [map_mul]
  have heq_deg : polyVarDeg p * (p ^ ((i : ℕ) - j + j) - p ^ j) + polyVarDeg p * (p ^ j - 1) =
      polyVarDeg p * (p ^ (i : ℕ) - 1) := by
    rw [show (i : ℕ) - j + j = (i : ℕ) by omega, ← Nat.left_distrib]; congr 1
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have h2 : p ^ j ≤ p ^ (i : ℕ) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [← heq_deg]
  exact tensor2Homogeneous_mul (tensor2Homogeneous_algebraMap_xi hp ((i : ℕ) - j) j)
    (tensor2Homogeneous_algebraMap_xi_inr p j)

private lemma tensor2Homogeneous_coprod_monomial {p : ℕ} (hp : p.Prime) (R : MilnorSeq) :
    Tensor2Homogeneous p (milnorSeqDeg p R)
      (algebraMap _ (DualSteenrodTensor2 p)
        (milnorCoprodPoly p (MvPolynomial.monomial R 1))) := by
  induction R using Finsupp.induction_linear with
  | zero =>
    rw [milnorSeqDeg_zero, MvPolynomial.monomial_zero', map_one, map_one, map_one]
    exact tensor2Homogeneous_one p
  | add R₁ R₂ ih₁ ih₂ =>
    rw [milnorSeqDeg_add, ← mul_one (1 : ZMod p), ← MvPolynomial.monomial_mul_monomial,
      map_mul, map_mul]
    exact tensor2Homogeneous_mul ih₁ ih₂
  | single i r =>
    rw [milnorSeqDeg_single]
    have hpow : (MvPolynomial.monomial (Finsupp.single i r) (1 : ZMod p)) =
        (MvPolynomial.X i) ^ r := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hpow, map_pow, map_pow]
    exact tensor2Homogeneous_pow (tensor2Homogeneous_coprod_xi hp i) r

private lemma tensor2Homogeneous_gen {p : ℕ} (s : ℕ ⊕ₗ ℕ) :
    Tensor2Homogeneous p
      (match ofLex s with | Sum.inl k => 2 * p ^ k - 1 | Sum.inr k => 2 * p ^ k - 1)
      (ExtAlg.gen (MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p)) s) := by
  intro EF hEF RS hRS
  have h1 : EF = {s} := by
    by_contra hne
    change EF ∈ (Finsupp.single {s} (1 : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p))).support at hEF
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne' (Ne.symm hne)] at hEF; exact hEF rfl
  subst h1
  change RS ∈ ((Finsupp.single {s} (1 : MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p))) {s}).support at hRS
  rw [Finsupp.single_eq_same, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hRS
  split_ifs at hRS with heq
  · subst heq; simp [tensor2Deg]
  · exact False.elim (hRS rfl)

private lemma tensor2Homogeneous_tauCoprodTarget {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    Tensor2Homogeneous p (2 * p ^ k - 1) (tauCoprodTarget p k) := by
  rw [tauCoprodTarget_def]
  refine tensor2Homogeneous_add (tensor2Homogeneous_gen (toLex (Sum.inl k : ℕ ⊕ ℕ)))
    (tensor2Homogeneous_sum _ _ fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj; rw [Algebra.smul_def, map_pow]
  have heq_deg : polyVarDeg p * (p ^ (k - j + j) - p ^ j) + (2 * p ^ j - 1) = 2 * p ^ k - 1 := by
    rw [polyVarDeg_of_ne_two hp2, show k - j + j = k by omega]
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have h2 : p ^ j ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [← heq_deg, ← map_pow]
  exact tensor2Homogeneous_mul (tensor2Homogeneous_algebraMap_xi hp (k - j) j)
    (tensor2Homogeneous_gen (toLex (Sum.inr j : ℕ ⊕ ℕ)))

private lemma tensor2Homogeneous_prodSort_tau {p : ℕ} (hp : p.Prime) (E : MilnorExtIdx p) :
    Tensor2Homogeneous p (∑ k ∈ E.1, (2 * p ^ k - 1))
      (ExtAlg.prodSort (tauCoprodTarget p) E.1) := by
  by_cases hp2 : p = 2
  · rw [E.2 hp2, Finset.sum_empty, ExtAlg.prodSort_empty]; exact tensor2Homogeneous_one p
  · have haux : ∀ S : Finset ℕ,
        Tensor2Homogeneous p (∑ k ∈ S, (2 * p ^ k - 1))
          (ExtAlg.prodSort (tauCoprodTarget p) S) := fun S ↦ by
      induction S using Finset.induction_on_min with
      | empty => rw [Finset.sum_empty, ExtAlg.prodSort_empty]; exact tensor2Homogeneous_one p
      | insert a S ha ih =>
        rw [Finset.sum_insert (fun h ↦ (ha a h).false), ExtAlg.prodSort_insert_of_lt _ ha]
        exact tensor2Homogeneous_mul (tensor2Homogeneous_tauCoprodTarget hp hp2 a) ih
    exact haux E.1

lemma tensor2Homogeneous_dualBasisElem {p : ℕ} (hp : p.Prime) (K : MilnorBasisIdx p) :
    Tensor2Homogeneous p (milnorBasisDeg p K) (milnorCoprod p (dualBasisElem p K)) := by
  unfold dualBasisElem; rw [milnorCoprod_single, milnorBasisDeg_def, add_comm]
  exact tensor2Homogeneous_mul (tensor2Homogeneous_coprod_monomial hp K.2)
    (tensor2Homogeneous_prodSort_tau hp K.1)

/-- Degree homogeneity of Milnor's coproduct coefficients: `milnorCoprodCoeff p K I J = 0` whenever
`milnorBasisDeg p K ≠ milnorBasisDeg p I + milnorBasisDeg p J`. -/
theorem milnorCoprodCoeff_eq_zero_of_deg_ne (p : ℕ) [Fact p.Prime]
    (K I J : MilnorBasisIdx p)
    (hne : milnorBasisDeg p K ≠ milnorBasisDeg p I + milnorBasisDeg p J) :
    milnorCoprodCoeff p K I J = 0 := by
  have hp : p.Prime := Fact.out
  by_contra hcoeff
  unfold milnorCoprodCoeff at hcoeff
  have hRS := MvPolynomial.mem_support_iff.mpr hcoeff
  have hEF : pairFinset I.1.1 J.1.1 ∈ (milnorCoprod p (dualBasisElem p K)).coeff.support :=
    Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hRS
  have hhom := tensor2Homogeneous_dualBasisElem hp K _ hEF _ hRS
  rw [tensor2Deg_pair] at hhom; exact hne hhom.symm


end Papers.arxiv_2001_02138
end
