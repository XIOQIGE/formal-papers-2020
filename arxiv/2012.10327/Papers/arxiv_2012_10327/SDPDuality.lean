module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10327.SProcedure
public import PaperLib.Optimization.Conic.JointNumericalRange.PlanarDefinite

/-!
# Semidefinite Programming Duality for Problem `(Po4)` and $k$-Quadratic Extensions

This module formalizes Section 3.1 and Section 5 of Huu-Quang Nguyen, Ruey-Lin Sheu, and Yong Xia,
*Solving a new type of quadratic optimization problem having a joint numerical range constraint*
(`arXiv:2012.10327`), under standard Lean axioms:

1. **SDP LMI Matrix (`\eqref{sigma.1}`)**: `po4SDPMatrix` and its entrywise block lemmas,
   `po4SDPMatrix_posSemidef_iff`, and `po4SDPMatrix_posSemidef_iff_sProcedureCondG2`.
2. **Weak and Strong SDP Duality (`\label{thm3asdf}`, `\eqref{19aa}`) & Slater Sharpness**:
   `po4SDPOptEReal`, `po4SDPOptVal`, `po4SDP_weak_duality`, `po4SDP_strong_duality_of_slater`,
   `po4OptVal_eq_sdp_of_slater`, `po4SDP_strong_duality_unconstrained`,
   `po4OptVal_eq_sdp_unconstrained`, `po4SDP_no_slater_unattained_example`, and
   `po4SDP_no_slater_gap_example`.
3. **Section 3.1 Numerical Example (`main.tex:504-518`)**:
   `section31_example_duality_and_witness` and `section31_example_sdpMatrix_entries`.
4. **Section 5 $k$-Quadratic Extension (`main.tex:1527-1532`)**:
   `kQuadJointRange`, `kQuadObj`, `kQuadFeasibleSet`, `kQuadSProcedureG1`, `kQuadSProcedureG2`,
   `kQuadSDPMatrix`, `kQuadOptEReal`, `kQuadSDPOptEReal`, `kQuad_sProcedure_iff_of_slater`,
   `kQuad_sProcedure_iff_unconstrained`, and `kQuad_sdp_weak_and_strong_duality`.

## Formalization Notes

- Theorem 3 (`\label{thm3asdf}`, `arXiv:2012.10327v1`) relies on Theorem 1 and
  requires a constraint qualification (such as Slater strict feasibility) when linear constraints
  `z₁ a + z₂ b ≤ c` are present. `po4SDP_no_slater_unattained_example` shows that at the optimal
  value of `th1_counterexample_without_slater` the SDP is infeasible, and
  `po4SDP_no_slater_gap_example` constructs a convex instance with
  `po4SDPOptEReal = 0 < 1 = po4OptEReal`.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

private lemma convex_lt_comb {s t A B C D : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h1 : A < B) (h2 : C < D) : s * A + t * C < s * B + t * D := by
  by_cases hs0 : s = 0
  · subst hs0; nlinarith
  · have : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0); nlinarith

private lemma posSemidef_bivarQuadMatrix_diag {θ₁ θ₃ : ℝ} (h1 : 0 ≤ θ₁) (h3 : 0 ≤ θ₃) :
    (bivarQuadMatrix θ₁ 0 θ₃).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_bivarQuadMatrix θ₁ 0 θ₃, fun v ↦ ?_⟩
  simp only [bivarQuadMatrix_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma eReal_iInf_le_iSup_of_imp {Z M : Type*} (S : Set Z) (obj : Z → ℝ)
    (P : ℝ → M → Prop) (hNe : S.Nonempty)
    (hImp : ∀ γ : ℝ, (∀ z ∈ S, 0 ≤ obj z - γ) → ∃ m : M, P γ m) :
    (⨅ z ∈ S, (obj z : EReal)) ≤ ⨆ (γ : ℝ) (m : M) (_ : P γ m), (γ : EReal) := by
  set L : EReal := ⨅ z ∈ S, (obj z : EReal)
  induction hL : L using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    obtain ⟨m, hm⟩ := hImp r fun z hz ↦ by
      have hle : (r : EReal) ≤ (obj z : EReal) := by rw [← hL]; exact iInf₂_le z hz
      linarith [EReal.coe_le_coe_iff.mp hle]
    exact le_iSup_of_le r (le_iSup_of_le m (le_iSup_of_le hm le_rfl))
  | top =>
    obtain ⟨z₀, hz₀⟩ := hNe
    have hle : (⊤ : EReal) ≤ (obj z₀ : EReal) := by rw [← hL]; exact iInf₂_le z₀ hz₀
    exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top _)

/-! ### Section 3.1: SDP LMI Matrix `po4SDPMatrix` (`\eqref{sigma.1}`) -/

section SDPMatrix

section Entries

variable {n : Type*} {m : ℕ}
  (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ) (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
  (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) (γ α β : ℝ) (μ : Fin m → ℝ)

/-- The `(Fin 2 ⊕ n) ⊕ Unit` symmetric block matrix `M` in `\eqref{sigma.1}` (`main.tex:448-455`)
encoding the linear matrix inequality `M ⪰ 0` for `(G₂)`. -/
noncomputable def po4SDPMatrix : Matrix ((Fin 2 ⊕ n) ⊕ Unit) ((Fin 2 ⊕ n) ⊕ Unit) ℝ :=
  - Matrix.homogQuadMatrix
      (- Matrix.fromBlocks (bivarQuadMatrix θ₁ θ₂ θ₃) 0 0 (α • P + β • Q))
      (- Sum.elim ![((μ ⬝ᵥ a) + η₁ - α) / 2, ((μ ⬝ᵥ b) + η₂ - β) / 2] (α • p + β • q))
      (-(α * p₀ + β * q₀ - (μ ⬝ᵥ c) - γ))

/-- Definitional expansion of `po4SDPMatrix`. -/
lemma po4SDPMatrix_def : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ =
    - Matrix.homogQuadMatrix
        (- Matrix.fromBlocks (bivarQuadMatrix θ₁ θ₂ θ₃) 0 0 (α • P + β • Q))
        (- Sum.elim ![((μ ⬝ᵥ a) + η₁ - α) / 2, ((μ ⬝ᵥ b) + η₂ - β) / 2] (α • p + β • q))
        (-(α * p₀ + β * q₀ - (μ ⬝ᵥ c) - γ)) := rfl

/-- Entrywise evaluation of `po4SDPMatrix`. -/
@[simp, grind =]
lemma po4SDPMatrix_apply (i j : (Fin 2 ⊕ n) ⊕ Unit) :
    po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ i j =
      (- Matrix.homogQuadMatrix
          (- Matrix.fromBlocks (bivarQuadMatrix θ₁ θ₂ θ₃) 0 0 (α • P + β • Q))
          (- Sum.elim ![((μ ⬝ᵥ a) + η₁ - α) / 2, ((μ ⬝ᵥ b) + η₂ - β) / 2] (α • p + β • q))
          (-(α * p₀ + β * q₀ - (μ ⬝ᵥ c) - γ))) i j := rfl

/-- Top-left `2 × 2` block entry of `po4SDPMatrix` equals `bivarQuadMatrix θ₁ θ₂ θ₃`. -/
lemma po4SDPMatrix_inl_inl (i j : Fin 2) : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c
    γ α β μ (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = bivarQuadMatrix θ₁ θ₂ θ₃ i j := by
  rw [po4SDPMatrix_def]; simp
/-- Top-middle `2 × n` off-diagonal block of `po4SDPMatrix` is zero. -/
lemma po4SDPMatrix_inl_inr (i : Fin 2) (j : n) : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂
    a b c γ α β μ (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := by
  rw [po4SDPMatrix_def]; simp
/-- Middle-left `n × 2` off-diagonal block of `po4SDPMatrix` is zero. -/
lemma po4SDPMatrix_inr_inl (i : n) (j : Fin 2) : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂
    a b c γ α β μ (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0 := by
  rw [po4SDPMatrix_def]; simp
/-- Center `n × n` block entry of `po4SDPMatrix` equals `(α • P + β • Q) i j`. -/
lemma po4SDPMatrix_inr_inr (i j : n) : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c
    γ α β μ (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = (α • P + β • Q) i j := by
  rw [po4SDPMatrix_def]; simp
/-- Top-right `2 × 1` column entry of `po4SDPMatrix`. -/
lemma po4SDPMatrix_inl_inl_inr (i : Fin 2) (u : Unit) :
    po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ (Sum.inl (Sum.inl i)) (Sum.inr u) =
      ![((μ ⬝ᵥ a) + η₁ - α) / 2, ((μ ⬝ᵥ b) + η₂ - β) / 2] i := by
  rw [po4SDPMatrix_def]; simp
/-- Middle-right `n × 1` column entry of `po4SDPMatrix`. -/
lemma po4SDPMatrix_inl_inr_inr (i : n) (u : Unit) : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂
    a b c γ α β μ (Sum.inl (Sum.inr i)) (Sum.inr u) = (α • p + β • q) i := by
  rw [po4SDPMatrix_def]; simp
/-- Bottom-left `1 × 2` row entry of `po4SDPMatrix`. -/
lemma po4SDPMatrix_inr_inl_inl (u : Unit) (j : Fin 2) :
    po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ (Sum.inr u) (Sum.inl (Sum.inl j)) =
      ![((μ ⬝ᵥ a) + η₁ - α) / 2, ((μ ⬝ᵥ b) + η₂ - β) / 2] j := by
  rw [po4SDPMatrix_def]; simp
/-- Bottom-middle `1 × n` row entry of `po4SDPMatrix`. -/
lemma po4SDPMatrix_inr_inl_inr (u : Unit) (j : n) : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂
    a b c γ α β μ (Sum.inr u) (Sum.inl (Sum.inr j)) = (α • p + β • q) j := by
  rw [po4SDPMatrix_def]; simp
/-- Bottom-right scalar entry of `po4SDPMatrix`. -/
lemma po4SDPMatrix_inr_inr_unit (u v : Unit) : po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c
    γ α β μ (Sum.inr u) (Sum.inr v) = α * p₀ + β * q₀ - (μ ⬝ᵥ c) - γ := by
  rw [po4SDPMatrix_def]; simp

end Entries

private lemma inhomogQuad_po4_eq {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ) (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) (γ α β : ℝ) (μ : Fin m → ℝ)
    (x : n → ℝ) (z : ℝ × ℝ) :
    Matrix.inhomogQuad
        (Matrix.fromBlocks (bivarQuadMatrix θ₁ θ₂ θ₃)
          (0 : Matrix (Fin 2) n ℝ) (0 : Matrix n (Fin 2) ℝ) (α • P + β • Q))
        (Sum.elim ![((μ ⬝ᵥ a) + η₁ - α) / 2, ((μ ⬝ᵥ b) + η₂ - β) / 2] (α • p + β • q))
        (α * p₀ + β * q₀ - (μ ⬝ᵥ c) - γ) (Sum.elim ![z.1, z.2] x) =
      bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ + α * (Matrix.inhomogQuad P p p₀ x - z.1) +
        β * (Matrix.inhomogQuad Q q q₀ x - z.2) + ∑ i, μ i * (z.1 * a i + z.2 * b i - c i) := by
  rw [Matrix.inhomogQuad_apply, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, Matrix.zero_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, add_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    bivarQuadMatrix_def, bivarQuad_apply, Matrix.inhomogQuad_apply, Matrix.inhomogQuad_apply]
  have hsum : ∑ i : Fin m, μ i * (z.1 * a i + z.2 * b i - c i) =
      (μ ⬝ᵥ a) * z.1 + (μ ⬝ᵥ b) * z.2 - (μ ⬝ᵥ c) := by
    simp only [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- LMI characterization: when `P` and `Q` are symmetric, `0 ≤ po4SDPMatrix ... γ α β μ` holds if
and only if the Lagrangian inequality in `(G₂)` holds for all `(x, z) ∈ ℝⁿ × ℝ²`. -/
theorem po4SDPMatrix_posSemidef_iff {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ} {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) (γ α β : ℝ) (μ : Fin m → ℝ) :
    0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ ↔
      ∀ (x : n → ℝ) (z : ℝ × ℝ),
        0 ≤ bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ + α * (Matrix.inhomogQuad P p p₀ x - z.1) +
          β * (Matrix.inhomogQuad Q q q₀ x - z.2) + ∑ i, μ i * (z.1 * a i + z.2 * b i - c i) := by
  rw [po4SDPMatrix_def, neg_nonneg, Matrix.homogQuadMatrix_le_zero_iff]
  refine ⟨fun ⟨_, h⟩ x z ↦ ?_, fun h ↦ ⟨Matrix.IsSymm.neg ?_, fun w ↦ ?_⟩⟩
  · have hw := h (Sum.elim ![z.1, z.2] x)
    rw [Matrix.inhomogQuad_neg, neg_nonpos, inhomogQuad_po4_eq] at hw; exact hw
  · ext (i | i) (j | j)
    · exact (isSymm_bivarQuadMatrix θ₁ θ₂ θ₃).apply i j
    · simp
    · simp
    · exact ((hP.smul α).add (hQ.smul β)).apply i j
  · have hw : w = Sum.elim ![w (Sum.inl 0), w (Sum.inl 1)] (fun i ↦ w (Sum.inr i)) := by
      ext (i | i) <;> [fin_cases i <;> rfl; rfl]
    have hid := inhomogQuad_po4_eq P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ
      (fun i ↦ w (Sum.inr i)) (w (Sum.inl 0), w (Sum.inl 1))
    dsimp only at hid; rw [hw, Matrix.inhomogQuad_neg, neg_nonpos, hid]
    exact h (fun i ↦ w (Sum.inr i)) (w (Sum.inl 0), w (Sum.inl 1))

/-- Equivalence between SDP LMI feasibility `(∃ α β μ, μ ≥ 0 ∧ 0 ≤ po4SDPMatrix ...)` and
`SProcedureCondG2` (`(G₂)`). -/
theorem po4SDPMatrix_posSemidef_iff_sProcedureCondG2 {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ} {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (a b c : Fin m → ℝ) :
    (∃ (α β : ℝ) (μ : Fin m → ℝ),
      (∀ i, 0 ≤ μ i) ∧ 0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ) ↔
      SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c := by
  rw [SProcedureCondG2_def]
  exact exists₃_congr fun α β μ ↦ and_congr_right fun _ ↦
    po4SDPMatrix_posSemidef_iff hP hQ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ

end SDPMatrix

/-! ### Section 3.1: Weak Duality, Theorem 3, and Slater Sharpness -/

section SDPDualityTheorems

section OptDefs

variable {n : Type*} {m : ℕ}
  (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ) (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
  (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ)

/-- Extended-real optimal value `sup {γ | ∃ α β, μ ≥ 0, M(γ, α, β, μ) ⪰ 0}` of `\eqref{19aa}`. -/
noncomputable def po4SDPOptEReal : EReal :=
  ⨆ (γ : ℝ) (α : ℝ) (β : ℝ) (μ : Fin m → ℝ)
    (_ : (∀ i, 0 ≤ μ i) ∧ 0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ),
    (γ : EReal)
/-- Definitional expansion of `po4SDPOptEReal`. -/
lemma po4SDPOptEReal_def : po4SDPOptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
    ⨆ (γ : ℝ) (α : ℝ) (β : ℝ) (μ : Fin m → ℝ)
      (_ : (∀ i, 0 ≤ μ i) ∧ 0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ),
      (γ : EReal) := rfl

/-- Real-valued `sSup` optimal value of the SDP `\eqref{19aa}`. -/
noncomputable def po4SDPOptVal : ℝ :=
  sSup {γ : ℝ | ∃ (α β : ℝ) (μ : Fin m → ℝ),
    (∀ i, 0 ≤ μ i) ∧ 0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ}
/-- Definitional expansion of `po4SDPOptVal`. -/
lemma po4SDPOptVal_def : po4SDPOptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
    sSup {γ : ℝ | ∃ (α β : ℝ) (μ : Fin m → ℝ),
      (∀ i, 0 ≤ μ i) ∧ 0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ} := rfl

end OptDefs

/-- **Unconditional weak SDP duality**: for any symmetric `P, Q`, `po4SDPOptEReal ≤ po4OptEReal`. -/
theorem po4SDP_weak_duality {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} (p : n → ℝ) (p₀ : ℝ) {Q : Matrix n n ℝ} (q : n → ℝ) (q₀ : ℝ)
    (hP : P.IsSymm) (hQ : Q.IsSymm) (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) :
    po4SDPOptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c ≤
      po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c := by
  rw [po4SDPOptEReal_def, po4OptEReal_def]
  refine iSup_le fun γ ↦ iSup_le fun α ↦ iSup_le fun β ↦ iSup_le fun μ ↦ iSup_le fun h ↦
    le_iInf fun z ↦ le_iInf fun hz ↦ ?_
  have hG2 := (po4SDPMatrix_posSemidef_iff_sProcedureCondG2 hP hQ
    θ₁ θ₂ θ₃ η₁ η₂ γ a b c).mp ⟨α, β, μ, h⟩
  have hG1 := (SProcedureCondG1_iff P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c).mp
    (sProcedureCondG1_of_G2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c hG2) z hz
  exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma po4OptEReal_le_sdp_of_g1_imp {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ} {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) {θ₁ θ₂ θ₃ η₁ η₂ : ℝ} {a b c : Fin m → ℝ}
    (hNonempty : (po4FeasibleSet P p p₀ Q q q₀ a b c).Nonempty)
    (hImp : ∀ γ : ℝ, SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c →
      SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c) :
    po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c ≤
      po4SDPOptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c := by
  rw [po4OptEReal_def, po4SDPOptEReal_def]
  have hmain := eReal_iInf_le_iSup_of_imp (po4FeasibleSet P p p₀ Q q q₀ a b c)
    (bivarQuad θ₁ θ₂ θ₃ η₁ η₂)
    (fun γ (w : Σ _ : ℝ × ℝ, Fin m → ℝ) ↦
      (∀ i, 0 ≤ w.2 i) ∧ 0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ w.1.1 w.1.2 w.2)
    hNonempty fun γ hγ ↦ by
      obtain ⟨α, β, μ, hμ, hPSD⟩ :=
        (po4SDPMatrix_posSemidef_iff_sProcedureCondG2 hP hQ θ₁ θ₂ θ₃ η₁ η₂ γ a b c).mpr
          (hImp γ ((SProcedureCondG1_iff P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c).mpr hγ))
      exact ⟨⟨(α, β), μ⟩, hμ, hPSD⟩
  exact le_trans hmain (iSup_le fun γ ↦ iSup_le fun ⟨⟨α, β⟩, μ⟩ ↦ iSup_le fun h ↦
    le_iSup_of_le γ (le_iSup_of_le α (le_iSup_of_le β (le_iSup_of_le μ (le_iSup_of_le h le_rfl)))))

/-- **Theorem 3 (`\label{thm3asdf}`, `\eqref{19aa}`) under Slater's condition**: when `P, Q` are
symmetric, `bivarQuadMatrix θ₁ θ₂ θ₃` is positive semidefinite, `jointRange P p p₀ Q q q₀` is
convex, and Slater strict feasibility holds, `po4OptEReal = po4SDPOptEReal`. -/
theorem po4SDP_strong_duality_of_slater {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} (p : n → ℝ) (p₀ : ℝ) {Q : Matrix n n ℝ} (q : n → ℝ) (q₀ : ℝ)
    (hP : P.IsSymm) (hQ : Q.IsSymm) {θ₁ θ₂ θ₃ : ℝ} (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef)
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀)) (η₁ η₂ : ℝ) {a b c : Fin m → ℝ}
    (hSlater : ∃ x₀ : n → ℝ, ∀ i,
      Matrix.inhomogQuad P p p₀ x₀ * a i + Matrix.inhomogQuad Q q q₀ x₀ * b i < c i) :
    po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      po4SDPOptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  exact le_antisymm (po4OptEReal_le_sdp_of_g1_imp hP hQ
    ⟨(Matrix.inhomogQuad P p p₀ x₀, Matrix.inhomogQuad Q q q₀ x₀),
      ⟨mem_jointRange_iff.mpr ⟨x₀, rfl, rfl⟩, fun i ↦ le_of_lt (hx₀ i)⟩⟩
    fun γ ↦ (sProcedure_iff_of_slater hΘ hC ⟨x₀, hx₀⟩).mp)
    (po4SDP_weak_duality p p₀ q q₀ hP hQ θ₁ θ₂ θ₃ η₁ η₂ a b c)

/-- **Unconstrained Theorem 3 (`a = b = c = 0`)**: without linear constraints, `po4OptEReal =
po4SDPOptEReal` holds whenever `P, Q` are symmetric, `bivarQuadMatrix θ₁ θ₂ θ₃` is positive
semidefinite, and `jointRange P p p₀ Q q q₀` is convex. -/
theorem po4SDP_strong_duality_unconstrained {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} (p : n → ℝ) (p₀ : ℝ) {Q : Matrix n n ℝ} (q : n → ℝ) (q₀ : ℝ)
    (hP : P.IsSymm) (hQ : Q.IsSymm) {θ₁ θ₂ θ₃ : ℝ} (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef)
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀)) (η₁ η₂ : ℝ) :
    po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ (0 : Fin m → ℝ) 0 0 =
      po4SDPOptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ (0 : Fin m → ℝ) 0 0 :=
  le_antisymm (po4OptEReal_le_sdp_of_g1_imp hP hQ
    ⟨(Matrix.inhomogQuad P p p₀ 0, Matrix.inhomogQuad Q q q₀ 0),
      ⟨mem_jointRange_iff.mpr ⟨0, rfl, rfl⟩, fun _ ↦ by norm_num⟩⟩
    fun γ ↦ (sProcedure_iff_of_zero_constraints hΘ hC).mp)
    (po4SDP_weak_duality p p₀ q q₀ hP hQ θ₁ θ₂ θ₃ η₁ η₂ 0 0 0)

private lemma po4OptVal_eq_sdp_of_g1_iff {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ) (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (hP : P.IsSymm) (hQ : Q.IsSymm) (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ)
    (hNe : (po4FeasibleSet P p p₀ Q q q₀ a b c).Nonempty)
    (hIff : ∀ γ, SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c ↔
      SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c) :
    po4OptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      po4SDPOptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c := by
  rw [po4OptVal_def, po4SDPOptVal_def]
  obtain ⟨z₀, hz₀⟩ := hNe
  set S := bivarQuad θ₁ θ₂ θ₃ η₁ η₂ '' po4FeasibleSet P p p₀ Q q q₀ a b c
  set T := {γ : ℝ | ∃ (α β : ℝ) (μ : Fin m → ℝ),
    (∀ i, 0 ≤ μ i) ∧ 0 ≤ po4SDPMatrix P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c γ α β μ}
  have hT : ∀ γ : ℝ, γ ∈ T ↔ ∀ y ∈ S, γ ≤ y := fun γ ↦ by
    rw [Set.mem_ofPred_eq, po4SDPMatrix_posSemidef_iff_sProcedureCondG2 hP hQ, ← hIff γ,
      SProcedureCondG1_iff]
    simp only [S, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun z _ ↦ sub_nonneg
  by_cases hBdd : BddBelow S
  · obtain ⟨γ₀, hγ₀⟩ := id hBdd
    exact le_antisymm
      (le_csSup ⟨_, fun γ hγ ↦ (hT γ).mp hγ _ ⟨z₀, hz₀, rfl⟩⟩
        ((hT (sInf S)).mpr fun y hy ↦ csInf_le hBdd hy))
      (csSup_le ⟨γ₀, (hT γ₀).mpr hγ₀⟩ fun γ hγ ↦ le_csInf ⟨_, z₀, hz₀, rfl⟩ ((hT γ).mp hγ))
  · have hT_empty : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ hBdd ⟨γ, (hT γ).mp hγ⟩
    rw [Real.sInf_of_not_bddBelow hBdd, hT_empty, Real.sSup_empty]

/-- Real-valued `sSup` strong duality (`\eqref{19aa}`) under Slater's condition. -/
theorem po4OptVal_eq_sdp_of_slater {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} (p : n → ℝ) (p₀ : ℝ) {Q : Matrix n n ℝ} (q : n → ℝ) (q₀ : ℝ)
    (hP : P.IsSymm) (hQ : Q.IsSymm) {θ₁ θ₂ θ₃ : ℝ} (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef)
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀)) (η₁ η₂ : ℝ) {a b c : Fin m → ℝ}
    (hSlater : ∃ x₀ : n → ℝ, ∀ i,
      Matrix.inhomogQuad P p p₀ x₀ * a i + Matrix.inhomogQuad Q q q₀ x₀ * b i < c i) :
    po4OptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      po4SDPOptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  exact po4OptVal_eq_sdp_of_g1_iff P p p₀ Q q q₀ hP hQ θ₁ θ₂ θ₃ η₁ η₂ a b c
    ⟨(Matrix.inhomogQuad P p p₀ x₀, Matrix.inhomogQuad Q q q₀ x₀),
      ⟨mem_jointRange_iff.mpr ⟨x₀, rfl, rfl⟩, fun i ↦ le_of_lt (hx₀ i)⟩⟩
    fun _ ↦ sProcedure_iff_of_slater hΘ hC ⟨x₀, hx₀⟩

/-- Real-valued `sSup` strong duality (`\eqref{19aa}`) in the unconstrained case `a = b = c = 0`. -/
theorem po4OptVal_eq_sdp_unconstrained {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} (p : n → ℝ) (p₀ : ℝ) {Q : Matrix n n ℝ} (q : n → ℝ) (q₀ : ℝ)
    (hP : P.IsSymm) (hQ : Q.IsSymm) {θ₁ θ₂ θ₃ : ℝ} (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef)
    (hC : Convex ℝ (jointRange P p p₀ Q q q₀)) (η₁ η₂ : ℝ) :
    po4OptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ (0 : Fin m → ℝ) 0 0 =
      po4SDPOptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ (0 : Fin m → ℝ) 0 0 :=
  po4OptVal_eq_sdp_of_g1_iff P p p₀ Q q q₀ hP hQ θ₁ θ₂ θ₃ η₁ η₂ 0 0 0
    ⟨(Matrix.inhomogQuad P p p₀ 0, Matrix.inhomogQuad Q q q₀ 0),
      ⟨mem_jointRange_iff.mpr ⟨0, rfl, rfl⟩, fun _ ↦ by norm_num⟩⟩
    fun _ ↦ sProcedure_iff_of_zero_constraints hΘ hC

/-- **Unattained SDP optimum without Slater's condition**: in `th1_counterexample_without_slater`
from `SProcedure.lean`, `po4OptEReal = 0` while `0 ≤ po4SDPMatrix ... 0 α β μ` is infeasible. -/
theorem po4SDP_no_slater_unattained_example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let p : Fin 2 → ℝ := ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![1]; let c : Fin 1 → ℝ := ![0]
    po4OptEReal P p 0 Q 0 0 0 0 0 1 0 a b c = 0 ∧
      ¬ ∃ (α β : ℝ) (μ : Fin 1 → ℝ),
        (∀ i, 0 ≤ μ i) ∧ 0 ≤ po4SDPMatrix P p 0 Q 0 0 0 0 0 1 0 a b c 0 α β μ := by
  intro P p Q a b c
  obtain ⟨hP, hQ, _, _, _, hG1, _⟩ := th1_counterexample_without_slater
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [po4OptEReal_def]
    have hz0 : ((0 : ℝ), (0 : ℝ)) ∈ po4FeasibleSet P p 0 Q 0 0 a b c :=
      ⟨mem_jointRange_iff.mpr ⟨0, by simp, by simp⟩, fun i ↦ by fin_cases i; simp [a, b, c]⟩
    exact le_trans (iInf₂_le ((0 : ℝ), (0 : ℝ)) hz0) (by simp [bivarQuad_apply])
  · rw [po4OptEReal_def]
    refine le_iInf fun z ↦ le_iInf fun hz ↦ EReal.coe_le_coe_iff.mpr ?_
    have hge := (SProcedureCondG1_iff P p 0 Q 0 0 0 0 0 1 0 0 a b c).mp hG1 z hz
    linarith
  · rwa [po4SDPMatrix_posSemidef_iff_sProcedureCondG2 hP hQ 0 0 0 1 0 0 a b c]

/-- **Strict SDP duality gap without Slater's condition**: with `n = 2, m = 1`,
`f(x) = 2 x₀ x₁ + 1`, `g(x) = x₀²`, `F(z) = z₁²`, and `z₂ ≤ 0`, `P` and `Q` are symmetric and
linearly independent, `jointRange` is convex, `bivarQuadMatrix 1 0 0` is positive semidefinite,
yet `po4SDPOptEReal = 0 < 1 = po4OptEReal`. -/
theorem po4SDP_no_slater_gap_example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![1]; let c : Fin 1 → ℝ := ![0]
    P.IsSymm ∧ Q.IsSymm ∧ LinearIndependent ℝ ![P, Q] ∧
      Convex ℝ (jointRange P 0 1 Q 0 0) ∧ (bivarQuadMatrix 1 0 0).PosSemidef ∧
      po4SDPOptEReal P 0 1 Q 0 0 1 0 0 0 0 a b c <
        po4OptEReal P 0 1 Q 0 0 1 0 0 0 0 a b c := by
  intro P Q a b c
  have hP : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQ : Q.IsSymm := Matrix.isSymm_diagonal _
  have hLin : LinearIndependent ℝ ![P, Q] := Fintype.linearIndependent_iff.mpr fun coeff h i ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; have h1 := congr_fun (congr_fun h 0) 1
    norm_num [Fin.sum_univ_two, P, Q] at h0 h1
    fin_cases i <;> simp_all
  have hConv := jointRange_convex_of_linearIndependent hP hQ hLin 0 0 1 0
  have hΘ : (bivarQuadMatrix 1 0 0).PosSemidef := posSemidef_bivarQuadMatrix_diag zero_le_one le_rfl
  have hf : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad P 0 1 x = 2 * x 0 * x 1 + 1 := fun x ↦ by
    simp [P, Matrix.inhomogQuad_apply, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hg : ∀ x : Fin 2 → ℝ, Matrix.inhomogQuad Q 0 0 x = x 0 ^ 2 := fun x ↦ by
    simp [Q, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hOpt : po4OptEReal P 0 1 Q 0 0 1 0 0 0 0 a b c = 1 := by
    rw [po4OptEReal_def]
    refine le_antisymm ?_ (le_iInf fun z ↦ le_iInf fun hz ↦ ?_)
    · have hz1 : ((1 : ℝ), (0 : ℝ)) ∈ po4FeasibleSet P 0 1 Q 0 0 a b c :=
        ⟨mem_jointRange_iff.mpr ⟨0, by rw [hf]; norm_num, by rw [hg]; norm_num⟩,
          fun i ↦ by fin_cases i; simp [a, b, c]⟩
      exact le_trans (iInf₂_le ((1 : ℝ), (0 : ℝ)) hz1) (by simp [bivarQuad_apply])
    · rw [(show (1 : EReal) = ((1 : ℝ) : EReal) by rfl), EReal.coe_le_coe_iff]
      obtain ⟨hz_jr, hlin⟩ := mem_po4FeasibleSet_iff.mp hz
      obtain ⟨x, hx1, hx2⟩ := mem_jointRange_iff.mp hz_jr
      have hz2 : z.2 ≤ 0 := by simpa [a, b, c] using hlin 0
      rw [hg] at hx2; have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      rw [hf, hx0] at hx1; simp [bivarQuad_apply, show z.1 = 1 by linarith]
  have hSDP : po4SDPOptEReal P 0 1 Q 0 0 1 0 0 0 0 a b c ≤ 0 := by
    rw [po4SDPOptEReal_def]
    refine iSup_le fun γ ↦ iSup_le fun α ↦ iSup_le fun β ↦ iSup_le fun μ ↦
      iSup_le fun ⟨_, h⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [po4SDPMatrix_posSemidef_iff hP hQ] at h
    have hα : α = 0 := by
      by_contra! hα0
      have hs := h ![1, (γ - α - β - 1) / (2 * α)] (0, 0); rw [hf, hg] at hs
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        bivarQuad_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, sub_zero, zero_sub, one_pow, mul_one, a, b, c, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hs
      have hdiv : 2 * 1 * ((γ - α - β - 1) / (2 * α)) * α = γ - α - β - 1 := by
        field_simp [hα0]
      nlinarith
    have h0 := h 0 (0, 0); rw [hf, hg] at h0; simp [bivarQuad_apply, hα, a, b, c] at h0; linarith
  exact ⟨hP, hQ, hLin, hConv, hΘ,
    lt_of_le_of_lt hSDP (by rw [hOpt]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one)⟩

end SDPDualityTheorems

/-! ### Section 3.1: Numerical Example (`main.tex:504-518`) -/

section Section31Example

/-- **Section 3.1 Numerical Example (`main.tex:504-518`)**: for `P = diagonal ![1, 2, 3]`,
`p = ![0, 1, 1]`, `p₀ = 7`, `Q = !![1, -2, 2; -2, 1, 3; 2, 3, 1]`, `q = ![1, 2, 3]`, `q₀ = 2`,
`Θ = bivarQuadMatrix 1 0 2`, `η = (1, 2)`, and `a = b = c = 0`, we establish `P.PosDef`,
convexity of `jointRange`, positive semidefiniteness of `Θ`, strong SDP duality, and an explicit
rational PSD witness `(γ = 6, α = 2, β = 0)` certifying `(6 : EReal) ≤ po4OptEReal`. -/
theorem section31_example_duality_and_witness :
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let p : Fin 3 → ℝ := ![0, 1, 1]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 2; -2, 1, 3; 2, 3, 1]
    let q : Fin 3 → ℝ := ![1, 2, 3]
    P.PosDef ∧ P.IsSymm ∧ Q.IsSymm ∧ LinearIndependent ℝ ![P, Q] ∧
      Convex ℝ (jointRange P p 7 Q q 2) ∧ (bivarQuadMatrix 1 0 2).PosSemidef ∧
      (∀ m : ℕ,
        po4OptEReal P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 =
          po4SDPOptEReal P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 ∧
        po4OptVal P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 =
          po4SDPOptVal P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 ∧
        0 ≤ po4SDPMatrix P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 6 2 0 0 ∧
        (6 : EReal) ≤ po4OptEReal P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0) := by
  intro P p Q q
  have hP_pd : P.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP : P.IsSymm := Matrix.isSymm_diagonal _
  have hQ : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hLin : LinearIndependent ℝ ![P, Q] := Fintype.linearIndependent_iff.mpr fun coeff h i ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; have h1 := congr_fun (congr_fun h 0) 1
    norm_num [Fin.sum_univ_two, P, Q] at h0 h1
    fin_cases i <;> simp_all
  have hConv := jointRange_convex_of_linearIndependent hP hQ hLin p q 7 2
  have hΘ : (bivarQuadMatrix 1 0 2).PosSemidef :=
    posSemidef_bivarQuadMatrix_diag zero_le_one (by norm_num)
  have hPSD : ∀ m : ℕ,
      0 ≤ po4SDPMatrix P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 6 2 0 0 := by
    intro m; rw [po4SDPMatrix_posSemidef_iff hP hQ]; intro x z
    have hf : Matrix.inhomogQuad P p 7 x =
        x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 + 2 * x 1 + 2 * x 2 + 7 := by
      simp [P, p, Matrix.inhomogQuad_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
      ring
    rw [hf, bivarQuad_apply]
    simp only [Pi.zero_apply, zero_mul, sub_zero, mul_zero, add_zero, Finset.sum_const_zero]
    nlinarith [sq_nonneg (z.1 - 1 / 2), sq_nonneg (z.2 + 1 / 2), sq_nonneg (x 0),
      sq_nonneg (x 1 + 1 / 2), sq_nonneg (x 2 + 1 / 3)]
  refine ⟨hP_pd, hP, hQ, hLin, hConv, hΘ, fun m ↦ ⟨
    po4SDP_strong_duality_unconstrained p 7 q 2 hP hQ hΘ hConv 1 2,
    po4OptVal_eq_sdp_unconstrained p 7 q 2 hP hQ hΘ hConv 1 2, hPSD m, ?_⟩⟩
  have hle : (6 : EReal) ≤ po4SDPOptEReal P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 := by
    rw [po4SDPOptEReal_def]
    exact le_iSup_of_le 6 (le_iSup_of_le 2 (le_iSup_of_le 0 (le_iSup_of_le 0
      (le_iSup_of_le ⟨fun _ ↦ le_rfl, hPSD m⟩ le_rfl))))
  exact le_trans hle (po4SDP_weak_duality p 7 q 2 hP hQ 1 0 2 1 2 0 0 0)

/-- **Section 3.1 Explicit `6 × 6` LMI Matrix (`main.tex:510-518`)**: entry-for-entry verification
that `po4SDPMatrix` on the Section 3.1 numerical example equals the explicit `6 × 6` symmetric
matrix in `main.tex:510-518`. -/
theorem section31_example_sdpMatrix_entries {m : ℕ} (γ α β : ℝ) (μ : Fin m → ℝ) :
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let p : Fin 3 → ℝ := ![0, 1, 1]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 2; -2, 1, 3; 2, 3, 1]
    let q : Fin 3 → ℝ := ![1, 2, 3]
    let e : Fin 6 → (Fin 2 ⊕ Fin 3) ⊕ Unit :=
      ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 0),
        Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2), Sum.inr ()]
    (Matrix.of fun i j : Fin 6 ↦
        po4SDPMatrix P p 7 Q q 2 1 0 2 1 2 (0 : Fin m → ℝ) 0 0 γ α β μ (e i) (e j)) =
      !![1, 0, 0, 0, 0, (1 - α) / 2;
         0, 2, 0, 0, 0, (2 - β) / 2;
         0, 0, α + β, -2 * β, 2 * β, β;
         0, 0, -2 * β, 2 * α + β, 3 * β, α + 2 * β;
         0, 0, 2 * β, 3 * β, 3 * α + β, α + 3 * β;
         (1 - α) / 2, (2 - β) / 2, β, α + 2 * β, α + 3 * β, 7 * α + 2 * β - γ] := by
  intro P p Q q e
  have he : ∀ k : Fin 6,
      (k = 0 ∧ e k = Sum.inl (Sum.inl 0)) ∨ (k = 1 ∧ e k = Sum.inl (Sum.inl 1)) ∨
      (k = 2 ∧ e k = Sum.inl (Sum.inr 0)) ∨ (k = 3 ∧ e k = Sum.inl (Sum.inr 1)) ∨
      (k = 4 ∧ e k = Sum.inl (Sum.inr 2)) ∨ (k = 5 ∧ e k = Sum.inr ()) := by decide
  ext i j
  rw [Matrix.of_apply]
  rcases he i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
  rcases he j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
  simp only [hi, hj] <;>
  simp only [po4SDPMatrix_inl_inl, po4SDPMatrix_inl_inr, po4SDPMatrix_inr_inl, po4SDPMatrix_inr_inr,
    po4SDPMatrix_inl_inl_inr, po4SDPMatrix_inl_inr_inr, po4SDPMatrix_inr_inl_inl,
    po4SDPMatrix_inr_inl_inr, po4SDPMatrix_inr_inr_unit, bivarQuadMatrix_def, P, p, Q, q,
    Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    dotProduct_zero, zero_add, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
  norm_num <;>
  ring

end Section31Example

/-! ### Section 5: $k$-Quadratic Extension (`main.tex:1527-1532`) -/

section KQuadraticExtension

section KQuadDefs

variable {n : Type*} {k m : ℕ}
  (P : Fin k → Matrix n n ℝ) (p : Fin k → n → ℝ) (p₀ : Fin k → ℝ)
  (Θ : Matrix (Fin k) (Fin k) ℝ) (η : Fin k → ℝ)

/-- The joint numerical range `{(f₁(x), ..., f_k(x)) | x ∈ ℝⁿ}` of `k` inhomogeneous quadratic
functions `f_j(x) = Matrix.inhomogQuad (P j) (p j) (p₀ j) x` (`main.tex:1529`). -/
def kQuadJointRange [Fintype n] (k : ℕ)
    (P : Fin k → Matrix n n ℝ) (p : Fin k → n → ℝ) (p₀ : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.range fun (x : n → ℝ) (j : Fin k) ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x
/-- Definitional expansion of `kQuadJointRange`. -/
lemma kQuadJointRange_def [Fintype n] (k : ℕ)
    (P : Fin k → Matrix n n ℝ) (p : Fin k → n → ℝ) (p₀ : Fin k → ℝ) :
    kQuadJointRange k P p p₀ =
      Set.range fun (x : n → ℝ) (j : Fin k) ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x := rfl
/-- Membership characterization for `kQuadJointRange`. -/
@[simp, grind =]
lemma mem_kQuadJointRange_iff [Fintype n] {k : ℕ}
    {P : Fin k → Matrix n n ℝ} {p : Fin k → n → ℝ} {p₀ : Fin k → ℝ} {z : Fin k → ℝ} :
    z ∈ kQuadJointRange k P p p₀ ↔
      ∃ x : n → ℝ, ∀ j : Fin k, Matrix.inhomogQuad (P j) (p j) (p₀ j) x = z j := by
  simp [kQuadJointRange_def, funext_iff]

/-- The $k$-variable quadratic objective `F(z) = zᵀ Θ z + ηᵀ z` (`main.tex:1532`). -/
def kQuadObj (z : Fin k → ℝ) : ℝ := z ⬝ᵥ Θ *ᵥ z + η ⬝ᵥ z
/-- Definitional expansion of `kQuadObj`. -/
lemma kQuadObj_def : kQuadObj Θ η = fun z : Fin k → ℝ ↦ z ⬝ᵥ Θ *ᵥ z + η ⬝ᵥ z := rfl
/-- Evaluation formula for `kQuadObj`. -/
@[simp, grind =]
lemma kQuadObj_apply (z : Fin k → ℝ) : kQuadObj Θ η z = z ⬝ᵥ Θ *ᵥ z + η ⬝ᵥ z := rfl

/-- Feasible set `kQuadJointRange k P p p₀ ∩ {z | ∀ i, A i ⬝ᵥ z ≤ c i}` of the $k$-quadratic
problem. -/
def kQuadFeasibleSet [Fintype n] (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) : Set (Fin k → ℝ) :=
  kQuadJointRange k P p p₀ ∩ {z | ∀ i : Fin m, A i ⬝ᵥ z ≤ c i}
/-- Definitional expansion of `kQuadFeasibleSet`. -/
lemma kQuadFeasibleSet_def [Fintype n] (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) :
    kQuadFeasibleSet P p p₀ A c =
      kQuadJointRange k P p p₀ ∩ {z | ∀ i : Fin m, A i ⬝ᵥ z ≤ c i} := rfl
/-- Membership characterization for `kQuadFeasibleSet`. -/
@[simp, grind =]
lemma mem_kQuadFeasibleSet_iff [Fintype n] (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ)
    {z : Fin k → ℝ} :
    z ∈ kQuadFeasibleSet P p p₀ A c ↔
      z ∈ kQuadJointRange k P p p₀ ∧ ∀ i : Fin m, A i ⬝ᵥ z ≤ c i := Iff.rfl

/-- Condition `(G₁)` for `k` quadratic functions (`main.tex:1527`). -/
def kQuadSProcedureG1 [Fintype n] (γ : ℝ) (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) : Prop :=
  ∀ (x : n → ℝ) (z : Fin k → ℝ),
    (∀ j : Fin k, Matrix.inhomogQuad (P j) (p j) (p₀ j) x = z j) →
    (∀ i : Fin m, A i ⬝ᵥ z ≤ c i) → 0 ≤ kQuadObj Θ η z - γ
/-- Definitional expansion of `kQuadSProcedureG1`. -/
lemma kQuadSProcedureG1_def [Fintype n] (γ : ℝ) (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) :
    kQuadSProcedureG1 P p p₀ Θ η γ A c ↔
      ∀ (x : n → ℝ) (z : Fin k → ℝ),
        (∀ j : Fin k, Matrix.inhomogQuad (P j) (p j) (p₀ j) x = z j) →
        (∀ i : Fin m, A i ⬝ᵥ z ≤ c i) → 0 ≤ kQuadObj Θ η z - γ := Iff.rfl
/-- Feasible-set characterization of `kQuadSProcedureG1`. -/
@[simp, grind =]
lemma kQuadSProcedureG1_iff [Fintype n] (γ : ℝ) (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) :
    kQuadSProcedureG1 P p p₀ Θ η γ A c ↔
      ∀ z ∈ kQuadFeasibleSet P p p₀ A c, 0 ≤ kQuadObj Θ η z - γ := by
  simp only [kQuadSProcedureG1_def, mem_kQuadFeasibleSet_iff, mem_kQuadJointRange_iff]
  exact ⟨fun h z ⟨⟨x, hx⟩, hlin⟩ ↦ h x z hx hlin, fun h x z hx hlin ↦ h z ⟨⟨x, hx⟩, hlin⟩⟩

/-- Condition `(G₂)` for `k` quadratic functions (`main.tex:1527`). -/
def kQuadSProcedureG2 [Fintype n] (γ : ℝ) (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) : Prop :=
  ∃ (α : Fin k → ℝ) (μ : Fin m → ℝ), (∀ i : Fin m, 0 ≤ μ i) ∧
    ∀ (x : n → ℝ) (z : Fin k → ℝ),
      0 ≤ kQuadObj Θ η z - γ +
        ∑ j : Fin k, α j * (Matrix.inhomogQuad (P j) (p j) (p₀ j) x - z j) +
        ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i)
/-- Definitional expansion of `kQuadSProcedureG2`. -/
lemma kQuadSProcedureG2_def [Fintype n] (γ : ℝ) (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) :
    kQuadSProcedureG2 P p p₀ Θ η γ A c ↔
      ∃ (α : Fin k → ℝ) (μ : Fin m → ℝ), (∀ i : Fin m, 0 ≤ μ i) ∧
        ∀ (x : n → ℝ) (z : Fin k → ℝ),
          0 ≤ kQuadObj Θ η z - γ +
            ∑ j : Fin k, α j * (Matrix.inhomogQuad (P j) (p j) (p₀ j) x - z j) +
            ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i) := Iff.rfl

/-- LMI matrix `((Fin k ⊕ n) ⊕ Unit)` for the $k$-quadratic $\mathcal{S}$-procedure. -/
noncomputable def kQuadSDPMatrix (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ)
    (γ : ℝ) (α : Fin k → ℝ) (μ : Fin m → ℝ) :
    Matrix ((Fin k ⊕ n) ⊕ Unit) ((Fin k ⊕ n) ⊕ Unit) ℝ :=
  - Matrix.homogQuadMatrix
      (- Matrix.fromBlocks Θ 0 0 (∑ j : Fin k, α j • P j))
      (- Sum.elim (fun j : Fin k ↦ (η j - α j + ∑ i : Fin m, μ i * A i j) / 2)
        (∑ j : Fin k, α j • p j))
      (-(∑ j : Fin k, α j * p₀ j - ∑ i : Fin m, μ i * c i - γ))
/-- Definitional expansion of `kQuadSDPMatrix`. -/
lemma kQuadSDPMatrix_def (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ)
    (γ : ℝ) (α : Fin k → ℝ) (μ : Fin m → ℝ) :
    kQuadSDPMatrix P p p₀ Θ η A c γ α μ =
      - Matrix.homogQuadMatrix
          (- Matrix.fromBlocks Θ 0 0 (∑ j : Fin k, α j • P j))
          (- Sum.elim (fun j : Fin k ↦ (η j - α j + ∑ i : Fin m, μ i * A i j) / 2)
            (∑ j : Fin k, α j • p j))
          (-(∑ j : Fin k, α j * p₀ j - ∑ i : Fin m, μ i * c i - γ)) := rfl
/-- Entrywise evaluation of `kQuadSDPMatrix`. -/
@[simp, grind =]
lemma kQuadSDPMatrix_apply (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ)
    (γ : ℝ) (α : Fin k → ℝ) (μ : Fin m → ℝ) (i j : (Fin k ⊕ n) ⊕ Unit) :
    kQuadSDPMatrix P p p₀ Θ η A c γ α μ i j =
      (- Matrix.homogQuadMatrix
          (- Matrix.fromBlocks Θ 0 0 (∑ j : Fin k, α j • P j))
          (- Sum.elim (fun j : Fin k ↦ (η j - α j + ∑ i : Fin m, μ i * A i j) / 2)
            (∑ j : Fin k, α j • p j))
          (-(∑ j : Fin k, α j * p₀ j - ∑ i : Fin m, μ i * c i - γ))) i j := rfl

/-- Extended-real infimum of the $k$-quadratic problem. -/
noncomputable def kQuadOptEReal [Fintype n] (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) : EReal :=
  ⨅ z ∈ kQuadFeasibleSet P p p₀ A c, (kQuadObj Θ η z : EReal)
/-- Definitional expansion of `kQuadOptEReal`. -/
lemma kQuadOptEReal_def [Fintype n] (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) :
    kQuadOptEReal P p p₀ Θ η A c =
      ⨅ z ∈ kQuadFeasibleSet P p p₀ A c, (kQuadObj Θ η z : EReal) := rfl

/-- Extended-real SDP supremum of the $k$-quadratic problem. -/
noncomputable def kQuadSDPOptEReal (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) : EReal :=
  ⨆ (γ : ℝ) (α : Fin k → ℝ) (μ : Fin m → ℝ)
    (_ : (∀ i, 0 ≤ μ i) ∧ 0 ≤ kQuadSDPMatrix P p p₀ Θ η A c γ α μ), (γ : EReal)
/-- Definitional expansion of `kQuadSDPOptEReal`. -/
lemma kQuadSDPOptEReal_def (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) :
    kQuadSDPOptEReal P p p₀ Θ η A c =
      ⨆ (γ : ℝ) (α : Fin k → ℝ) (μ : Fin m → ℝ)
        (_ : (∀ i, 0 ≤ μ i) ∧ 0 ≤ kQuadSDPMatrix P p p₀ Θ η A c γ α μ), (γ : EReal) := rfl

end KQuadDefs

private lemma inhomogQuad_kQuad_eq {n : Type*} [Fintype n] {k m : ℕ}
    (P : Fin k → Matrix n n ℝ) (p : Fin k → n → ℝ) (p₀ : Fin k → ℝ)
    (Θ : Matrix (Fin k) (Fin k) ℝ) (η : Fin k → ℝ) (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ)
    (γ : ℝ) (α : Fin k → ℝ) (μ : Fin m → ℝ) (x : n → ℝ) (z : Fin k → ℝ) :
    Matrix.inhomogQuad
        (Matrix.fromBlocks Θ (0 : Matrix (Fin k) n ℝ) (0 : Matrix n (Fin k) ℝ)
          (∑ j : Fin k, α j • P j))
        (Sum.elim (fun j : Fin k ↦ (η j - α j + ∑ i : Fin m, μ i * A i j) / 2)
          (∑ j : Fin k, α j • p j))
        (∑ j : Fin k, α j * p₀ j - ∑ i : Fin m, μ i * c i - γ) (Sum.elim z x) =
      kQuadObj Θ η z - γ +
        ∑ j : Fin k, α j * (Matrix.inhomogQuad (P j) (p j) (p₀ j) x - z j) +
        ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i) := by
  rw [Matrix.inhomogQuad_apply, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, Matrix.zero_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, Matrix.sum_mulVec, dotProduct_sum, sum_dotProduct,
    mul_add, kQuadObj_apply]
  have hQ : (∑ j : Fin k, x ⬝ᵥ (α j • P j) *ᵥ x) = ∑ j : Fin k, α j * (x ⬝ᵥ P j *ᵥ x) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hp : 2 * ∑ j : Fin k, (α j • p j) ⬝ᵥ x = ∑ j : Fin k, α j * (2 * (p j ⬝ᵥ x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_dotProduct, smul_eq_mul]; ring
  have hz : 2 * ((fun j : Fin k ↦ (η j - α j + ∑ i : Fin m, μ i * A i j) / 2) ⬝ᵥ z) =
      η ⬝ᵥ z - (∑ j : Fin k, α j * z j) + ∑ i : Fin m, μ i * (A i ⬝ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum]
    have h1 : ∀ j : Fin k, 2 * ((η j - α j + ∑ i : Fin m, μ i * A i j) / 2 * z j) =
        η j * z j - α j * z j + ∑ i : Fin m, μ i * (A i j * z j) := fun j ↦ by
      have h2 : 2 * ((η j - α j + ∑ i : Fin m, μ i * A i j) / 2 * z j) =
          η j * z j - α j * z j + (∑ i : Fin m, μ i * A i j) * z j := by ring
      rw [h2, Finset.sum_mul]; exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  have hRHS1 : ∑ j : Fin k, α j * (Matrix.inhomogQuad (P j) (p j) (p₀ j) x - z j) =
      (∑ j : Fin k, α j * (x ⬝ᵥ P j *ᵥ x)) + (∑ j : Fin k, α j * (2 * (p j ⬝ᵥ x))) +
        (∑ j : Fin k, α j * p₀ j) - ∑ j : Fin k, α j * z j := by
    simp only [Matrix.inhomogQuad_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hRHS2 : ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i) =
      (∑ i : Fin m, μ i * (A i ⬝ᵥ z)) - ∑ i : Fin m, μ i * c i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hQ, hp, hz, hRHS1, hRHS2]; ring

/-- LMI characterization for the $k$-quadratic $\mathcal{S}$-procedure (`main.tex:1527-1532`). -/
theorem kQuadSDPMatrix_posSemidef_iff {n : Type*} [Fintype n] {k m : ℕ}
    {P : Fin k → Matrix n n ℝ} (hP : ∀ j, (P j).IsSymm) (p : Fin k → n → ℝ) (p₀ : Fin k → ℝ)
    {Θ : Matrix (Fin k) (Fin k) ℝ} (hΘ : Θ.IsSymm) (η : Fin k → ℝ)
    (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ) (γ : ℝ) (α : Fin k → ℝ) (μ : Fin m → ℝ) :
    0 ≤ kQuadSDPMatrix P p p₀ Θ η A c γ α μ ↔
      ∀ (x : n → ℝ) (z : Fin k → ℝ),
        0 ≤ kQuadObj Θ η z - γ +
          ∑ j : Fin k, α j * (Matrix.inhomogQuad (P j) (p j) (p₀ j) x - z j) +
          ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i) := by
  rw [kQuadSDPMatrix_def, neg_nonneg, Matrix.homogQuadMatrix_le_zero_iff]
  refine ⟨fun ⟨_, h⟩ x z ↦ ?_, fun h ↦ ⟨Matrix.IsSymm.neg ?_, fun w ↦ ?_⟩⟩
  · have hw := h (Sum.elim z x)
    rw [Matrix.inhomogQuad_neg, neg_nonpos, inhomogQuad_kQuad_eq] at hw; exact hw
  · ext (i | i) (j | j)
    · exact hΘ.apply i j
    · simp
    · simp
    · simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ ↦ congrArg (α r * ·) ((hP r).apply i j)
  · have hw : w = Sum.elim (fun j ↦ w (Sum.inl j)) (fun i ↦ w (Sum.inr i)) := by
      ext (j | i) <;> rfl
    have hid := inhomogQuad_kQuad_eq P p p₀ Θ η A c γ α μ
      (fun i ↦ w (Sum.inr i)) (fun j ↦ w (Sum.inl j))
    rw [hw, Matrix.inhomogQuad_neg, neg_nonpos, hid]
    exact h (fun i ↦ w (Sum.inr i)) (fun j ↦ w (Sum.inl j))

private lemma exists_kQuad_sLemma_hyperplane {n : Type*} [Fintype n] {k m : ℕ}
    {P : Fin k → Matrix n n ℝ} {p : Fin k → n → ℝ} {p₀ : Fin k → ℝ}
    {Θ : Matrix (Fin k) (Fin k) ℝ} {η : Fin k → ℝ} {γ : ℝ}
    {A : Fin m → Fin k → ℝ} {c : Fin m → ℝ}
    (hΘ : Θ.PosSemidef) (hC : Convex ℝ (kQuadJointRange k P p p₀))
    (hG1 : kQuadSProcedureG1 P p p₀ Θ η γ A c)
    (hNonempty : (kQuadFeasibleSet P p p₀ A c).Nonempty) :
    ∃ (t : ℝ) (αbar : Fin k → ℝ) (γbar : ℝ),
      0 ≤ t ∧ (∀ z : Fin k → ℝ, 0 ≤ kQuadObj Θ η z - γ - t * (αbar ⬝ᵥ z + γbar)) ∧
      (∀ z ∈ kQuadFeasibleSet P p p₀ A c, 0 ≤ αbar ⬝ᵥ z + γbar) := by
  let D₃ : Set (Fin k → ℝ) := {z | kQuadObj Θ η z - γ < 0}
  by_cases hD3 : D₃.Nonempty
  · obtain ⟨z₃, hz₃⟩ := hD3; obtain ⟨z₀, hz₀⟩ := hNonempty
    have hD3_conv : Convex ℝ D₃ := by
      intro u hu v hv a b ha hb hab
      simp only [D₃, Set.mem_ofPred_eq, sub_lt_zero, kQuadObj_apply] at hu hv ⊢
      have hvu : v ⬝ᵥ Θ *ᵥ u = u ⬝ᵥ Θ *ᵥ v := by
        rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hΘ.isHermitian.isSymm.eq]
      have hquad : a * (u ⬝ᵥ Θ *ᵥ u + η ⬝ᵥ u) + b * (v ⬝ᵥ Θ *ᵥ v + η ⬝ᵥ v) -
          ((a • u + b • v) ⬝ᵥ Θ *ᵥ (a • u + b • v) + η ⬝ᵥ (a • u + b • v)) =
          a * b * ((u - v) ⬝ᵥ Θ *ᵥ (u - v)) := by
        have : b = 1 - a := by linarith
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, dotProduct_add,
          add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct,
          smul_eq_mul, hvu]
        rw [this]; ring
      have hnn : 0 ≤ a * b * ((u - v) ⬝ᵥ Θ *ᵥ (u - v)) :=
        mul_nonneg (mul_nonneg ha hb) (by simpa using hΘ.dotProduct_mulVec_nonneg (u - v))
      have hcomb := convex_lt_comb ha hb hab hu hv
      have hγ : a * γ + b * γ = γ := by linear_combination γ * hab
      linarith
    have hD3_open : IsOpen D₃ := isOpen_Iio.preimage
      (by
        simp only [dotProduct, mulVec]
        fun_prop : Continuous fun z : Fin k → ℝ ↦ z ⬝ᵥ Θ *ᵥ z + η ⬝ᵥ z - γ)
    have hFeas_conv : Convex ℝ (kQuadFeasibleSet P p p₀ A c) := by
      refine hC.inter fun u hu v hv s t hs ht hst i ↦ ?_
      simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hu hv ⊢
      have h2 := add_le_add (mul_le_mul_of_nonneg_left (hu i) hs)
        (mul_le_mul_of_nonneg_left (hv i) ht)
      have hc : s * c i + t * c i = c i := by linear_combination c i * hst
      linarith
    have hdisj : Disjoint D₃ (kQuadFeasibleSet P p p₀ A c) :=
      Set.disjoint_left.mpr fun z hzD3 hzF ↦ by
        have := (kQuadSProcedureG1_iff P p p₀ Θ η γ A c).mp hG1 z hzF
        simp only [D₃, Set.mem_ofPred_eq, sub_lt_zero, sub_nonneg] at hzD3 this
        linarith
    obtain ⟨ℓ, u, hℓ_D3, hℓ_Feas⟩ := geometric_hahn_banach_open hD3_conv hD3_open hFeas_conv hdisj
    let αbar : Fin k → ℝ := fun j ↦ ℓ (Pi.single j 1); let γbar : ℝ := -u
    have hℓ_eval : ∀ z : Fin k → ℝ, ℓ z = αbar ⬝ᵥ z := fun z ↦ by
      have hz : z = ∑ j : Fin k, z j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, αbar]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm (z j) _
    have hsep_D3 : ∀ z ∈ D₃, αbar ⬝ᵥ z + γbar < 0 := fun z hz ↦ by
      have := hℓ_D3 z hz; rw [hℓ_eval] at this; linarith
    have hsep_Feas : ∀ z ∈ kQuadFeasibleSet P p p₀ A c, 0 ≤ αbar ⬝ᵥ z + γbar := fun z hz ↦ by
      have := hℓ_Feas z hz; rw [hℓ_eval] at this; linarith
    have hnorm_pos : 0 < ∑ j : Fin k, αbar j ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm fun heq ↦ ?_)
      have hzero : ∀ j : Fin k, αbar j = 0 := fun j ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp heq j (Finset.mem_univ j))
      have h1 := hsep_D3 z₃ hz₃; have h2 := hsep_Feas z₀ hz₀
      simp only [dotProduct, hzero, zero_mul, Finset.sum_const_zero, zero_add] at h1 h2; linarith
    have hhalf : ∀ (w v : Fin k → ℝ), 2 * (fun j ↦ -w j / 2) ⬝ᵥ v = -(w ⬝ᵥ v) := fun w v ↦ by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hB_eval : ∀ v : Fin k → ℝ,
        Matrix.inhomogQuad (0 : Matrix (Fin k) (Fin k) ℝ) (fun j ↦ -αbar j / 2) (-γbar) v =
          -(αbar ⬝ᵥ v + γbar) := fun v ↦ by
      rw [Matrix.inhomogQuad_apply, Matrix.zero_mulVec, dotProduct_zero, zero_add, hhalf]; ring
    have hA_eval : ∀ v : Fin k → ℝ,
        Matrix.inhomogQuad (-Θ) (fun j ↦ -η j / 2) γ v = -(kQuadObj Θ η v - γ) := fun v ↦ by
      rw [Matrix.inhomogQuad_apply, kQuadObj_apply, Matrix.neg_mulVec, dotProduct_neg, hhalf]; ring
    have hSlater_B : ∃ v₀ : Fin k → ℝ, Matrix.inhomogQuad
        (0 : Matrix (Fin k) (Fin k) ℝ) (fun j ↦ -αbar j / 2) (-γbar) v₀ < 0 := by
      let denom : ℝ := ∑ j : Fin k, αbar j ^ 2
      refine ⟨fun j ↦ (1 - γbar) * αbar j / denom, ?_⟩; rw [hB_eval]
      have hdot : αbar ⬝ᵥ (fun j ↦ (1 - γbar) * αbar j / denom) = 1 - γbar := by
        have h1 : (∑ j : Fin k, αbar j * ((1 - γbar) * αbar j / denom)) =
            (1 - γbar) * denom / denom := by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [dotProduct, h1, mul_div_cancel_right₀ _ hnorm_pos.ne']
      linarith
    obtain ⟨t, ht, ht_ineq⟩ := (Matrix.sLemma_inhomog_iff hΘ.isHermitian.isSymm.neg
      Matrix.isSymm_zero hSlater_B).mp (fun v hv ↦ by
        rw [hB_eval] at hv; rw [hA_eval]
        have hnot : v ∉ D₃ := fun hmem ↦ by have := hsep_D3 v hmem; linarith
        simp only [D₃, Set.mem_ofPred_eq, not_lt] at hnot; linarith)
    refine ⟨t, αbar, γbar, ht, fun z ↦ ?_, hsep_Feas⟩
    have hspec := ht_ineq z; rw [hA_eval, hB_eval] at hspec; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hD3
    refine ⟨0, 0, 0, le_rfl, fun z ↦ ?_, fun _ _ ↦ by norm_num⟩
    have hz_not : z ∉ D₃ := by rw [hD3]; exact notMem_empty z
    simp only [D₃, Set.mem_ofPred_eq, not_lt] at hz_not; linarith

private lemma exists_kQuad_farkas_multipliers_of_slater {n : Type*} [Fintype n] {k m : ℕ}
    {P : Fin k → Matrix n n ℝ} {p : Fin k → n → ℝ} {p₀ : Fin k → ℝ}
    {A : Fin m → Fin k → ℝ} {c : Fin m → ℝ} {t : ℝ} {αbar : Fin k → ℝ} {γbar : ℝ}
    (hC : Convex ℝ (kQuadJointRange k P p p₀)) (ht : 0 < t)
    (hsep : ∀ z ∈ kQuadFeasibleSet P p p₀ A c, 0 ≤ αbar ⬝ᵥ z + γbar)
    (hSlater : ∃ x₀ : n → ℝ,
      ∀ i : Fin m, A i ⬝ᵥ (fun j ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x₀) < c i) :
    ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧
      ∀ z ∈ kQuadJointRange k P p p₀,
        0 ≤ t * (αbar ⬝ᵥ z + γbar) + ∑ i, μ i * (A i ⬝ᵥ z - c i) := by
  let D₁ : Set (Fin k → ℝ) := kQuadJointRange k P p p₀
  let W : Set (ℝ × (Fin m → ℝ)) :=
    {w | ∃ z ∈ D₁, t * (αbar ⬝ᵥ z + γbar) < w.1 ∧ ∀ i, A i ⬝ᵥ z - c i < w.2 i}
  have hW_conv : Convex ℝ W := by
    have haff : ∀ (w : Fin k → ℝ) (d u v : ℝ) (z₁ z₂ : Fin k → ℝ), u + v = 1 →
        w ⬝ᵥ (u • z₁ + v • z₂) - d = u * (w ⬝ᵥ z₁ - d) + v * (w ⬝ᵥ z₂ - d) :=
      fun w d u v z₁ z₂ huv ↦ by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc
          _ = u * (w ⬝ᵥ z₁) + v * (w ⬝ᵥ z₂) - d * (u + v) := by rw [huv, mul_one]
          _ = _ := by ring
    rintro ⟨r₁, y₁⟩ ⟨z₁, hz₁, hr₁, hy₁⟩ ⟨r₂, y₂⟩ ⟨z₂, hz₂, hr₂, hy₂⟩ u v hu hv huv
    refine ⟨u • z₁ + v • z₂, hC hz₁ hz₂ hu hv huv, ?_, fun i ↦ ?_⟩
    · have hid : t * (αbar ⬝ᵥ (u • z₁ + v • z₂) + γbar) =
          u * (t * (αbar ⬝ᵥ z₁ + γbar)) + v * (t * (αbar ⬝ᵥ z₂ + γbar)) := by
        have h1 := haff αbar (-γbar) u v z₁ z₂ huv; linear_combination t * h1
      rw [hid]; exact convex_lt_comb hu hv huv hr₁ hr₂
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [haff (A i) (c i) u v z₁ z₂ huv]; exact convex_lt_comb hu hv huv (hy₁ i) (hy₂ i)
  have hW_open : IsOpen W := by
    have hW_eq : W = ⋃ z ∈ D₁,
        ({w : ℝ × (Fin m → ℝ) | t * (αbar ⬝ᵥ z + γbar) < w.1} ∩
          ⋂ i : Fin m, {w : ℝ × (Fin m → ℝ) | A i ⬝ᵥ z - c i < w.2 i}) := by
      ext w; simp only [W, mem_iUnion, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, exists_prop]
    rw [hW_eq]
    refine isOpen_biUnion fun z _ ↦ IsOpen.inter (isOpen_Ioi.preimage continuous_fst)
      (isOpen_iInter_of_finite fun i ↦
        isOpen_Ioi.preimage ((continuous_apply i).comp continuous_snd))
  have h0_notMem : (0 : ℝ × (Fin m → ℝ)) ∉ W := by
    rintro ⟨z, hzD1, hlt, hlin⟩
    have hge := hsep z ⟨hzD1, fun i ↦ le_of_lt (by simpa using hlin i)⟩
    simp only [Prod.fst_zero] at hlt; nlinarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hW_conv hW_open h0_notMem
  let μ₀ : ℝ := f (1, 0); let μ' : Fin m → ℝ := fun i ↦ f (0, Pi.single i 1)
  have hf_eval : ∀ (r : ℝ) (y : Fin m → ℝ), f (r, y) = μ₀ * r + ∑ i, μ' i * y i := fun r y ↦ by
    have hdecomp : (r, y) = r • ((1 : ℝ), (0 : Fin m → ℝ)) +
        ∑ i : Fin m, y i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum]; simp only [map_smul, smul_eq_mul, μ₀, μ', mul_comm r]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) _)
  have hf_pos : ∀ (z : Fin k → ℝ) (r : ℝ) (y : Fin m → ℝ), z ∈ D₁ →
      t * (αbar ⬝ᵥ z + γbar) < r → (∀ i, A i ⬝ᵥ z - c i < y i) →
      0 < μ₀ * r + ∑ i, μ' i * y i :=
    fun z r y hz hr hy ↦ by have := hf (r, y) ⟨z, hz, hr, hy⟩; rwa [map_zero, hf_eval] at this
  have hf_nonneg : ∀ (z : Fin k → ℝ) (r : ℝ) (y : Fin m → ℝ), z ∈ D₁ →
      t * (αbar ⬝ᵥ z + γbar) ≤ r → (∀ i, A i ⬝ᵥ z - c i ≤ y i) →
      0 ≤ μ₀ * r + ∑ i, μ' i * y i := by
    intro z r y hz hr hy; by_contra! hneg
    set S := μ₀ * r + ∑ i, μ' i * y i; set K := |μ₀ + ∑ i, μ' i| + 1
    let ε := (-S) / (2 * K); have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hpos := hf_pos z (r + ε) (fun i ↦ y i + ε) hz (by linarith) (fun i ↦ by linarith [hy i])
    have hexp : μ₀ * (r + ε) + ∑ i, μ' i * (y i + ε) = S + ε * (μ₀ + ∑ i, μ' i) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, S]; ring
    have h1 : ε * (μ₀ + ∑ i, μ' i) ≤ ε * K :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) hε.le
    have h2 : ε * K = (-S) / 2 := by dsimp [ε]; field_simp [show K ≠ 0 by positivity]
    linarith
  have hnonneg_of_ray : ∀ a w : ℝ, (∀ s : ℝ, 0 ≤ s → 0 ≤ a + s * w) → 0 ≤ w := by
    intro a w h; by_contra! hw
    have ha0 : 0 ≤ a := by simpa using h 0 le_rfl
    have hs := h ((a + 1) / (-w)) (div_nonneg (by linarith) (by linarith))
    have hmul : (a + 1) / (-w) * (-w) = a + 1 := div_mul_cancel₀ _ (by linarith)
    linarith
  obtain ⟨x₀, hx₀⟩ := hSlater
  let z₀ : Fin k → ℝ := fun j ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x₀
  have hz₀ : z₀ ∈ D₁ := mem_kQuadJointRange_iff.mpr ⟨x₀, fun _ ↦ rfl⟩
  let r₀ : ℝ := t * (αbar ⬝ᵥ z₀ + γbar); let y₀ : Fin m → ℝ := fun i ↦ A i ⬝ᵥ z₀ - c i
  have hμ₀_nonneg : 0 ≤ μ₀ := hnonneg_of_ray (μ₀ * r₀ + ∑ i, μ' i * y₀ i) μ₀ fun s hs ↦ by
    have hnn := hf_nonneg z₀ (r₀ + s) y₀ hz₀ (by linarith) (fun _ ↦ le_rfl); linarith
  have hμ'_nonneg : ∀ j : Fin m, 0 ≤ μ' j := fun j ↦
    hnonneg_of_ray (μ₀ * r₀ + ∑ i, μ' i * y₀ i) (μ' j) fun s hs ↦ by
      have hnn := hf_nonneg z₀ r₀ (Function.update y₀ j (y₀ j + s)) hz₀ le_rfl fun i ↦ by
        dsimp [y₀]; by_cases hij : i = j <;> simp [hij]; linarith
      have hupd : (fun i ↦ μ' i * Function.update y₀ j (y₀ j + s) i) =
          Function.update (fun i ↦ μ' i * y₀ i) j (μ' j * (y₀ j + s)) := by
        ext i; by_cases hij : i = j <;> simp [hij]
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ μ' i * y₀ i) (Finset.mem_univ j)
      rw [Finset.erase_eq] at hsplit
      rw [hupd, Finset.sum_update_of_mem (Finset.mem_univ j)] at hnn; linarith
  have hμ₀_pos : 0 < μ₀ := by
    have hpos_eval := hf_pos z₀ (r₀ + 1) 0 hz₀ (by linarith)
      (fun i ↦ by simp only [Pi.zero_apply, sub_lt_zero]; exact hx₀ i)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hpos_eval
    by_contra! hle; have hμ₀_eq : μ₀ = 0 := le_antisymm hle hμ₀_nonneg
    rw [hμ₀_eq, zero_mul] at hpos_eval; exact lt_irrefl 0 hpos_eval
  refine ⟨fun i ↦ μ' i / μ₀, fun i ↦ div_nonneg (hμ'_nonneg i) (le_of_lt hμ₀_pos), fun z hz ↦ ?_⟩
  have hcomb := hf_nonneg z (t * (αbar ⬝ᵥ z + γbar)) (fun i ↦ A i ⬝ᵥ z - c i) hz le_rfl
    (fun _ ↦ le_rfl)
  have hdiv :
      (μ₀ * (t * (αbar ⬝ᵥ z + γbar)) + ∑ i, μ' i * (A i ⬝ᵥ z - c i)) / μ₀ =
      t * (αbar ⬝ᵥ z + γbar) + ∑ i, (μ' i / μ₀) * (A i ⬝ᵥ z - c i) := by
    rw [add_div, mul_div_cancel_left₀ _ hμ₀_pos.ne', Finset.sum_div]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [← hdiv]; exact div_nonneg hcomb (le_of_lt hμ₀_pos)

private lemma kQuad_sProcedure_iff_of_farkas {n : Type*} [Fintype n] {k m : ℕ}
    {P : Fin k → Matrix n n ℝ} {p : Fin k → n → ℝ} {p₀ : Fin k → ℝ}
    {Θ : Matrix (Fin k) (Fin k) ℝ} (hΘ : Θ.PosSemidef)
    (hC : Convex ℝ (kQuadJointRange k P p p₀)) (η : Fin k → ℝ) (γ : ℝ)
    {A : Fin m → Fin k → ℝ} {c : Fin m → ℝ}
    (hNe : (kQuadFeasibleSet P p p₀ A c).Nonempty)
    (hFarkasImp : ∀ (t : ℝ) (αbar : Fin k → ℝ) (γbar : ℝ), 0 < t →
      (∀ z ∈ kQuadFeasibleSet P p p₀ A c, 0 ≤ αbar ⬝ᵥ z + γbar) →
      ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧
        ∀ z ∈ kQuadJointRange k P p p₀,
          0 ≤ t * (αbar ⬝ᵥ z + γbar) + ∑ i, μ i * (A i ⬝ᵥ z - c i)) :
    kQuadSProcedureG1 P p p₀ Θ η γ A c ↔ kQuadSProcedureG2 P p p₀ Θ η γ A c := by
  refine ⟨fun hG1 ↦ ?_, fun ⟨α, μ, hμ, hpos⟩ x z hx hlin ↦ ?_⟩
  · obtain ⟨t, αbar, γbar, ht, hsLemma, hsep⟩ := exists_kQuad_sLemma_hyperplane hΘ hC hG1 hNe
    have hOfMult : ∀ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) →
        (∀ z ∈ kQuadJointRange k P p p₀,
          0 ≤ t * (αbar ⬝ᵥ z + γbar) + ∑ i, μ i * (A i ⬝ᵥ z - c i)) →
        kQuadSProcedureG2 P p p₀ Θ η γ A c := by
      intro μ hμ hFarkas
      let α : Fin k → ℝ := fun j ↦ t * αbar j + ∑ i : Fin m, μ i * A i j
      refine ⟨α, μ, hμ, fun x z ↦ ?_⟩
      let zx : Fin k → ℝ := fun j ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x
      have hlin_z := hsLemma z
      have hlin_x := hFarkas zx (mem_kQuadJointRange_iff.mpr ⟨x, fun _ ↦ rfl⟩)
      have hsplit : ∑ j : Fin k, α j * (zx j - z j) + ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i) =
          t * (αbar ⬝ᵥ zx - αbar ⬝ᵥ z) + ∑ i : Fin m, μ i * (A i ⬝ᵥ zx - c i) := by
        have h1' : ∑ j : Fin k, α j * (zx j - z j) =
            t * (αbar ⬝ᵥ zx - αbar ⬝ᵥ z) + ∑ i : Fin m, μ i * (A i ⬝ᵥ zx - A i ⬝ᵥ z) := by
          simp_rw [α, add_mul, Finset.sum_add_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
          simp only [dotProduct]
          refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
          · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1', add_assoc, ← Finset.sum_add_distrib]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      have hid_t :
          t * (αbar ⬝ᵥ zx - αbar ⬝ᵥ z) = t * (αbar ⬝ᵥ zx + γbar) - t * (αbar ⬝ᵥ z + γbar) := by
        ring
      change 0 ≤ kQuadObj Θ η z - γ + (∑ j, α j * (zx j - z j)) + ∑ i, μ i * (A i ⬝ᵥ z - c i)
      rw [add_assoc, hsplit, hid_t]; linarith
    by_cases ht0 : t = 0
    · exact hOfMult 0 (fun _ ↦ le_rfl) fun z _ ↦ by simp [ht0]
    · obtain ⟨μ, hμ, hF⟩ := hFarkasImp t αbar γbar (lt_of_le_of_ne ht (Ne.symm ht0)) hsep
      exact hOfMult μ hμ hF
  · have hspec := hpos x z
    have h1 : ∑ j : Fin k, α j * (Matrix.inhomogQuad (P j) (p j) (p₀ j) x - z j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hx j, sub_self, mul_zero]
    have h2 : ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (sub_nonpos.mpr (hlin i))
    rw [h1] at hspec; linarith

/-- **Section 5 $k$-Quadratic $\mathcal{S}$-Procedure under Slater's Condition
(`main.tex:1527-1532`)**. -/
theorem kQuad_sProcedure_iff_of_slater {n : Type*} [Fintype n] {k m : ℕ}
    {P : Fin k → Matrix n n ℝ} {p : Fin k → n → ℝ} {p₀ : Fin k → ℝ}
    {Θ : Matrix (Fin k) (Fin k) ℝ} (hΘ : Θ.PosSemidef)
    (hC : Convex ℝ (kQuadJointRange k P p p₀)) (η : Fin k → ℝ) (γ : ℝ)
    {A : Fin m → Fin k → ℝ} {c : Fin m → ℝ}
    (hSlater : ∃ x₀ : n → ℝ,
      ∀ i : Fin m, A i ⬝ᵥ (fun j ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x₀) < c i) :
    kQuadSProcedureG1 P p p₀ Θ η γ A c ↔ kQuadSProcedureG2 P p p₀ Θ η γ A c := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  exact kQuad_sProcedure_iff_of_farkas hΘ hC η γ
    ⟨fun j ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x₀,
      ⟨mem_kQuadJointRange_iff.mpr ⟨x₀, fun _ ↦ rfl⟩, fun i ↦ le_of_lt (hx₀ i)⟩⟩
    fun _ _ _ ht hsep ↦ exists_kQuad_farkas_multipliers_of_slater hC ht hsep ⟨x₀, hx₀⟩

/-- **Section 5 Unconstrained $k$-Quadratic $\mathcal{S}$-Procedure (`A = 0, c = 0`)**. -/
theorem kQuad_sProcedure_iff_unconstrained {n : Type*} [Fintype n] {k m : ℕ}
    {P : Fin k → Matrix n n ℝ} {p : Fin k → n → ℝ} {p₀ : Fin k → ℝ}
    {Θ : Matrix (Fin k) (Fin k) ℝ} (hΘ : Θ.PosSemidef)
    (hC : Convex ℝ (kQuadJointRange k P p p₀)) (η : Fin k → ℝ) (γ : ℝ) :
    kQuadSProcedureG1 P p p₀ Θ η γ (0 : Fin m → Fin k → ℝ) 0 ↔
      kQuadSProcedureG2 P p p₀ Θ η γ (0 : Fin m → Fin k → ℝ) 0 :=
  kQuad_sProcedure_iff_of_farkas hΘ hC η γ
    ⟨fun j ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) 0,
      ⟨mem_kQuadJointRange_iff.mpr ⟨0, fun _ ↦ rfl⟩, fun _ ↦ by simp⟩⟩
    fun t _ _ ht hsep ↦ ⟨0, fun _ ↦ le_rfl, fun z hz ↦ by
      have hge := hsep z ⟨hz, fun _ ↦ by simp⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact mul_nonneg (le_of_lt ht) hge⟩

/-- **Section 5 $k$-Quadratic Weak and Strong SDP Duality (`main.tex:1527-1532`)**. -/
theorem kQuad_sdp_weak_and_strong_duality {n : Type*} [Fintype n] {k m : ℕ}
    {P : Fin k → Matrix n n ℝ} (hP : ∀ j, (P j).IsSymm) (p : Fin k → n → ℝ) (p₀ : Fin k → ℝ)
    {Θ : Matrix (Fin k) (Fin k) ℝ} (hΘ : Θ.PosSemidef) (η : Fin k → ℝ) :
    (∀ (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ),
      kQuadSDPOptEReal P p p₀ Θ η A c ≤ kQuadOptEReal P p p₀ Θ η A c) ∧
    (Convex ℝ (kQuadJointRange k P p p₀) →
      (∀ (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ),
        (∃ x₀ : n → ℝ,
          ∀ i : Fin m, A i ⬝ᵥ (fun j ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x₀) < c i) →
        kQuadOptEReal P p p₀ Θ η A c = kQuadSDPOptEReal P p p₀ Θ η A c) ∧
      kQuadOptEReal P p p₀ Θ η (0 : Fin m → Fin k → ℝ) 0 =
        kQuadSDPOptEReal P p p₀ Θ η (0 : Fin m → Fin k → ℝ) 0) := by
  have hWeak : ∀ (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ),
      kQuadSDPOptEReal P p p₀ Θ η A c ≤ kQuadOptEReal P p p₀ Θ η A c := by
    intro A c; rw [kQuadSDPOptEReal_def, kQuadOptEReal_def]
    refine iSup_le fun γ ↦ iSup_le fun α ↦ iSup_le fun μ ↦ iSup_le fun ⟨hμ, hPSD⟩ ↦
      le_iInf fun z ↦ le_iInf fun hz ↦ ?_
    rw [kQuadSDPMatrix_posSemidef_iff hP p p₀ hΘ.isHermitian.isSymm η A c γ α μ] at hPSD
    obtain ⟨hx, hlin⟩ := (mem_kQuadFeasibleSet_iff P p p₀ A c).mp hz
    rw [mem_kQuadJointRange_iff] at hx; obtain ⟨x, hx⟩ := hx
    have hspec := hPSD x z
    have h1 : ∑ j : Fin k, α j * (Matrix.inhomogQuad (P j) (p j) (p₀ j) x - z j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hx j, sub_self, mul_zero]
    have h2 : ∑ i : Fin m, μ i * (A i ⬝ᵥ z - c i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (sub_nonpos.mpr (hlin i))
    rw [h1] at hspec; exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hStrongOfImp : ∀ (A : Fin m → Fin k → ℝ) (c : Fin m → ℝ),
      (kQuadFeasibleSet P p p₀ A c).Nonempty →
      (∀ γ : ℝ, kQuadSProcedureG1 P p p₀ Θ η γ A c → kQuadSProcedureG2 P p p₀ Θ η γ A c) →
      kQuadOptEReal P p p₀ Θ η A c = kQuadSDPOptEReal P p p₀ Θ η A c := by
    intro A c hNe hImp
    refine le_antisymm ?_ (hWeak A c)
    rw [kQuadOptEReal_def, kQuadSDPOptEReal_def]
    have hmain := eReal_iInf_le_iSup_of_imp (kQuadFeasibleSet P p p₀ A c) (kQuadObj Θ η)
      (fun γ (w : (Fin k → ℝ) × (Fin m → ℝ)) ↦
        (∀ i, 0 ≤ w.2 i) ∧ 0 ≤ kQuadSDPMatrix P p p₀ Θ η A c γ w.1 w.2)
      hNe fun γ hγ ↦ by
        obtain ⟨α, μ, hμ, hG2⟩ := hImp γ ((kQuadSProcedureG1_iff P p p₀ Θ η γ A c).mpr hγ)
        exact ⟨(α, μ), hμ,
          (kQuadSDPMatrix_posSemidef_iff hP p p₀ hΘ.isHermitian.isSymm η A c γ α μ).mpr hG2⟩
    refine le_trans hmain (iSup_le fun γ ↦ iSup_le fun ⟨α, μ⟩ ↦ iSup_le fun h ↦ ?_)
    exact le_iSup_of_le γ (le_iSup_of_le α (le_iSup_of_le μ (le_iSup_of_le h le_rfl)))
  refine ⟨hWeak, fun hC ↦ ⟨fun A c ⟨x₀, hx₀⟩ ↦ hStrongOfImp A c
    ⟨fun j : Fin k ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) x₀,
      ⟨mem_kQuadJointRange_iff.mpr ⟨x₀, fun _ ↦ rfl⟩, fun i ↦ le_of_lt (hx₀ i)⟩⟩
    fun γ ↦ (kQuad_sProcedure_iff_of_slater hΘ hC η γ ⟨x₀, hx₀⟩).mp,
    hStrongOfImp (0 : Fin m → Fin k → ℝ) 0
      ⟨fun j : Fin k ↦ Matrix.inhomogQuad (P j) (p j) (p₀ j) 0,
        ⟨mem_kQuadJointRange_iff.mpr ⟨0, fun _ ↦ rfl⟩, fun _ ↦ by simp⟩⟩
      fun γ ↦ (kQuad_sProcedure_iff_unconstrained hΘ hC η γ).mp⟩⟩

end KQuadraticExtension

end Papers.arxiv_2012_10327
