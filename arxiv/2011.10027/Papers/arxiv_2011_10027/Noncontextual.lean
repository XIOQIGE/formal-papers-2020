module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kirby, Andrew Tranter, Peter J.
   Love, "Contextual Subspace Variational Quantum Eigensolver", arXiv:2011.10027,
   https://arxiv.org/abs/2011.10027, DOI: https://doi.org/10.22331/q-2021-05-14-456. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10027.PauliAlgebra

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inference Closure, Noncontextuality, Generating Sets, and Quasi-Quantized Models

This module formalizes the core definitions of Section 1.1 (`main.tex:105-158`) and Appendix C
(`main.tex:767-855`) of Kirby, Tranter, and Love (`arXiv:2011.10027`): closure under inference,
closure under inference within a set, noncontextuality, independence, independent noncontextual
generating sets $\mathcal{R} = G \cup \{A_1, \dots, A_N\}$, parameter dimension bounds ($M < n$
and $M + N \le 2n + 1$), noncontextual states $(\vec{q}, \vec{r})$, and the classical objective
function (Eq. `\label{objfn}`, `main.tex:840`).

## Main definitions

* `Papers.arxiv_2011_10027.closureUnderInference`: **Definition 2**
  (`\label{closure_under_inference_def}`, `main.tex:777-780`).
* `Papers.arxiv_2011_10027.IsClosedUnderInferenceWithin`: **Definition 1**
  (`\label{closure_under_inference_within}`, `main.tex:116-119`, Eq. `\label{c_u_i_within}`).
* `Papers.arxiv_2011_10027.IsConsistentValuation`, `Papers.arxiv_2011_10027.IsNoncontextual`:
  **Definition 3** (`\label{noncontextuality_def}`, `main.tex:781-784`).
* `Papers.arxiv_2011_10027.IsIndependent`: **Definition 4** (`main.tex:805-808`).
* `Papers.arxiv_2011_10027.NoncontextualGenerators`,
  `Papers.arxiv_2011_10027.NoncontextualState`: independent generating set
  $\mathcal{R} = G \cup \{A_1, \dots, A_N\}$, state parameters $(\vec{q}, \vec{r})$, and classical
  objective function `NoncontextualState.objFn`.

## Main results

* `Papers.arxiv_2011_10027.NoncontextualGenerators.closureUnderInference_generatorSet_eq`:
  exact coset characterization of $\overline{\mathcal{R}}$.
* `Papers.arxiv_2011_10027.NoncontextualGenerators.isIndependent_generatorSet`: $\mathcal{R}$ is
  independent (`main.tex:804-815`).
* `Papers.arxiv_2011_10027.NoncontextualGenerators.isConsistentValuation_inducedExpect`: every
  $\pm 1$ assignment on $\mathcal{R}$ induces a consistent valuation on $\overline{\mathcal{R}}$
  (`main.tex:810`).
* `Papers.arxiv_2011_10027.NoncontextualGenerators.card_G_lt_of_pos`,
  `Papers.arxiv_2011_10027.NoncontextualGenerators.card_params_le`: $M < n$ when $N \ge 1$
  (`main.tex:202`) and $M + N \le 2n + 1$ (`main.tex:852`).
-/

public section

noncomputable section

open Complex Finset Matrix InformationTheory.Coding Cslib.Quantum
open scoped BigOperators

namespace Papers.arxiv_2011_10027

/-! ### 1. Closure under inference, noncontextuality, and independence -/

section InferenceDefs

variable {ι : Type*} [Fintype ι]

/-- Inductive membership predicate for the **closure under inference** $\overline{\mathcal{S}}$
(`\label{closure_under_inference_def}`, `main.tex:777-780`): minimal set of unsigned Pauli
operators containing $\mathcal{S}$ (and the empty product `1`) closed under commuting products. -/
inductive ClosureUnderInference (S : Set (UnsignedPauli ι)) : UnsignedPauli ι → Prop
  | mem {P : UnsignedPauli ι} : P ∈ S → ClosureUnderInference S P
  | one : ClosureUnderInference S 1
  | mul {A B : UnsignedPauli ι} :
      ClosureUnderInference S A → ClosureUnderInference S B →
      A.commutes B → ClosureUnderInference S (A.unsignedMul B)

/-- The **closure under inference** $\overline{\mathcal{S}}$ of a set `S` of unsigned Pauli
operators (`\label{closure_under_inference_def}`, `main.tex:777-780`). -/
def closureUnderInference (S : Set (UnsignedPauli ι)) : Set (UnsignedPauli ι) :=
  {P | ClosureUnderInference S P}

theorem subset_closureUnderInference (S : Set (UnsignedPauli ι)) :
    S ⊆ closureUnderInference S :=
  fun _ hP ↦ ClosureUnderInference.mem hP

theorem one_mem_closureUnderInference (S : Set (UnsignedPauli ι)) :
    (1 : UnsignedPauli ι) ∈ closureUnderInference S :=
  ClosureUnderInference.one

theorem unsignedMul_mem_closureUnderInference {S : Set (UnsignedPauli ι)}
    {A B : UnsignedPauli ι} (hA : A ∈ closureUnderInference S)
    (hB : B ∈ closureUnderInference S) (hcomm : A.commutes B) :
    A.unsignedMul B ∈ closureUnderInference S :=
  ClosureUnderInference.mul hA hB hcomm

theorem closureUnderInference_mono {S T : Set (UnsignedPauli ι)} (hST : S ⊆ T) :
    closureUnderInference S ⊆ closureUnderInference T := by
  intro P hP
  induction hP with
  | mem h => exact ClosureUnderInference.mem (hST h)
  | one => exact ClosureUnderInference.one
  | mul _ _ hc ihA ihB => exact ClosureUnderInference.mul ihA ihB hc

theorem closureUnderInference_minimal {S T : Set (UnsignedPauli ι)}
    (hST : S ⊆ T) (h1 : (1 : UnsignedPauli ι) ∈ T)
    (hmul : ∀ A ∈ T, ∀ B ∈ T, A.commutes B → A.unsignedMul B ∈ T) :
    closureUnderInference S ⊆ T := by
  intro P hP
  induction hP with
  | mem h => exact hST h
  | one => exact h1
  | mul _ _ hc ihA ihB => exact hmul _ ihA _ ihB hc

/-- For any nonempty set `S`, `1` is already generated from `S` by self-multiplication `A * A = 1`,
so `closureUnderInference S` is minimal among all sets containing `S` and closed under commuting
products (`main.tex:779`). -/
theorem closureUnderInference_minimal_of_nonempty {S T : Set (UnsignedPauli ι)}
    (hne : S.Nonempty) (hST : S ⊆ T)
    (hmul : ∀ A ∈ T, ∀ B ∈ T, A.commutes B → A.unsignedMul B ∈ T) :
    closureUnderInference S ⊆ T := by
  obtain ⟨A, hA⟩ := hne
  have h1 : (1 : UnsignedPauli ι) ∈ T := by
    rw [← UnsignedPauli.unsignedMul_self A]
    exact hmul A (hST hA) A (hST hA) (UnsignedPauli.commutes_refl A)
  exact closureUnderInference_minimal hST h1 hmul

theorem closureUnderInference_idem (S : Set (UnsignedPauli ι)) :
    closureUnderInference (closureUnderInference S) = closureUnderInference S :=
  Set.Subset.antisymm
    (closureUnderInference_minimal Set.Subset.rfl (one_mem_closureUnderInference S)
      fun _ hA _ hB hc ↦ unsignedMul_mem_closureUnderInference hA hB hc)
    (subset_closureUnderInference _)

/-- **Definition 1 (`\label{closure_under_inference_within}`, `main.tex:116-119`, Eq.
`\label{c_u_i_within}`, `main.tex:796-800`)**: `S_nc` is closed under inference within `S` iff
`S_nc = closureUnderInference S_nc ∩ S`. -/
def IsClosedUnderInferenceWithin (S_nc S : Set (UnsignedPauli ι)) : Prop :=
  S_nc = closureUnderInference S_nc ∩ S

theorem isClosedUnderInferenceWithin_iff {S_nc S : Set (UnsignedPauli ι)} :
    IsClosedUnderInferenceWithin S_nc S ↔
      S_nc ⊆ S ∧ ∀ P ∈ S, P ∈ closureUnderInference S_nc → P ∈ S_nc := by
  constructor
  · intro h
    refine ⟨fun P hP ↦ (h ▸ hP).2, fun P hPS hPcl ↦ ?_⟩
    rw [h]; exact ⟨hPcl, hPS⟩
  · rintro ⟨hsub, hcl⟩
    ext P
    exact ⟨fun hP ↦ ⟨subset_closureUnderInference S_nc hP, hsub hP⟩,
      fun ⟨hPcl, hPS⟩ ↦ hcl P hPS hPcl⟩

/-- A **consistent value assignment** (`main.tex:781-784`) on $\overline{\mathcal{S}}$ assigns
values $\pm 1$ to every operator in $\overline{\mathcal{S}}$ with $v(I) = +1$ and
$v(A \cdot_{\text{unsig}} B) = s(A, B) v(A) v(B)$ for every commuting pair
$A, B \in \overline{\mathcal{S}}$. -/
def IsConsistentValuation (S : Set (UnsignedPauli ι)) (v : UnsignedPauli ι → ℝ) : Prop :=
  (∀ P ∈ closureUnderInference S, v P = 1 ∨ v P = -1) ∧
  v 1 = 1 ∧
  ∀ A ∈ closureUnderInference S, ∀ B ∈ closureUnderInference S,
    A.commutes B → v (A.unsignedMul B) = UnsignedPauli.commSign A B * v A * v B

theorem isConsistentValuation_iff {S : Set (UnsignedPauli ι)} {v : UnsignedPauli ι → ℝ} :
    IsConsistentValuation S v ↔
      (∀ P ∈ closureUnderInference S, v P = 1 ∨ v P = -1) ∧
      v 1 = 1 ∧
      ∀ A ∈ closureUnderInference S, ∀ B ∈ closureUnderInference S,
        A.commutes B → v (A.unsignedMul B) = UnsignedPauli.commSign A B * v A * v B := by
  exact Iff.rfl

theorem IsConsistentValuation.val_pm_one {S : Set (UnsignedPauli ι)} {v : UnsignedPauli ι → ℝ}
    (hv : IsConsistentValuation S v) {P : UnsignedPauli ι} (hP : P ∈ closureUnderInference S) :
    v P = 1 ∨ v P = -1 :=
  hv.1 P hP

theorem IsConsistentValuation.val_one {S : Set (UnsignedPauli ι)} {v : UnsignedPauli ι → ℝ}
    (hv : IsConsistentValuation S v) : v 1 = 1 :=
  hv.2.1

theorem IsConsistentValuation.val_mul {S : Set (UnsignedPauli ι)} {v : UnsignedPauli ι → ℝ}
    (hv : IsConsistentValuation S v) {A B : UnsignedPauli ι}
    (hA : A ∈ closureUnderInference S) (hB : B ∈ closureUnderInference S) (hAB : A.commutes B) :
    v (A.unsignedMul B) = UnsignedPauli.commSign A B * v A * v B :=
  hv.2.2 A hA B hB hAB

theorem IsConsistentValuation.of_closure_eq {S T : Set (UnsignedPauli ι)} {v : UnsignedPauli ι → ℝ}
    (hv : IsConsistentValuation S v) (h : closureUnderInference S = closureUnderInference T) :
    IsConsistentValuation T v := by
  simpa only [IsConsistentValuation, h] using hv

/-- **Definition 3 (`\label{noncontextuality_def}`, `main.tex:781-784`)**: a set `S` of Pauli
operators is **noncontextual** if it admits a consistent $\pm 1$ valuation on
$\overline{\mathcal{S}}$. -/
def IsNoncontextual (S : Set (UnsignedPauli ι)) : Prop :=
  ∃ v : UnsignedPauli ι → ℝ, IsConsistentValuation S v

theorem isNoncontextual_iff {S : Set (UnsignedPauli ι)} :
    IsNoncontextual S ↔ ∃ v : UnsignedPauli ι → ℝ, IsConsistentValuation S v := by
  exact Iff.rfl

/-- Any subset of a noncontextual set is noncontextual. -/
theorem IsNoncontextual.mono {S T : Set (UnsignedPauli ι)}
    (hT : IsNoncontextual T) (hST : S ⊆ T) : IsNoncontextual S := by
  obtain ⟨v, hval, h1, hmul⟩ := hT
  have hcl := closureUnderInference_mono hST
  exact ⟨v, fun P hP ↦ hval P (hcl hP), h1,
    fun A hA B hB hc ↦ hmul A (hcl hA) B (hcl hB) hc⟩

/-- **Definition 4 (`main.tex:805-808`)**: a set `R` of Pauli operators is **independent** if no
operator `A ∈ R` lies in the closure under inference of `R \ {A}`. -/
def IsIndependent (R : Set (UnsignedPauli ι)) : Prop :=
  ∀ A ∈ R, A ∉ closureUnderInference (R \ {A})

theorem isIndependent_iff {R : Set (UnsignedPauli ι)} :
    IsIndependent R ↔ ∀ A ∈ R, A ∉ closureUnderInference (R \ {A}) := by
  exact Iff.rfl

/-- An independent set never contains the identity operator `1`. -/
theorem IsIndependent.one_notMem {R : Set (UnsignedPauli ι)} (hR : IsIndependent R) :
    (1 : UnsignedPauli ι) ∉ R :=
  fun h1 ↦ hR 1 h1 (one_mem_closureUnderInference _)

/-- The universally commuting subset $\mathcal{Z} = \{P \in \mathcal{S} \mid \forall Q \in
\mathcal{S},\ [P, Q] = 0\}$ (`main.tex:108`, `main.tex:791`). -/
def universalCommuting (S : Set (UnsignedPauli ι)) : Set (UnsignedPauli ι) :=
  {P ∈ S | ∀ Q ∈ S, P.commutes Q}

theorem mem_universalCommuting_iff {S : Set (UnsignedPauli ι)} {P : UnsignedPauli ι} :
    P ∈ universalCommuting S ↔ P ∈ S ∧ ∀ Q ∈ S, P.commutes Q := by
  exact Iff.rfl

theorem universalCommuting_subset (S : Set (UnsignedPauli ι)) :
    universalCommuting S ⊆ S :=
  fun _ h ↦ h.1

end InferenceDefs

/-! ### 2. Commuting generator products and noncontextual generating sets -/

section Generators

variable {ι : Type*}

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Unsigned product $\bigoplus_{j : c_j = 1} G_j$ in `UnsignedPauli ι`. -/
def commutingUnsignedProd {M : ℕ} (G : Fin M → UnsignedPauli ι) (c : Fin M → ZMod 2) :
    UnsignedPauli ι :=
  ⟨∑ j : Fin M, c j • (G j).xVec, ∑ j : Fin M, c j • (G j).zVec⟩

theorem symplecticVec_commutingUnsignedProd {M : ℕ} (G : Fin M → UnsignedPauli ι)
    (c : Fin M → ZMod 2) :
    (commutingUnsignedProd G c).symplecticVec = ∑ j : Fin M, c j • (G j).symplecticVec := by
  ext q
  · simp [commutingUnsignedProd, Finset.sum_apply, Prod.fst_sum]
  · simp [commutingUnsignedProd, Finset.sum_apply, Prod.snd_sum]

variable [Fintype ι]

/-- Ordered product $\prod_{j : c_j = 1} G_j \in \mathrm{PauliOp}(\iota)$ for a commuting family
`G : Fin M → UnsignedPauli ι` and binary coefficient vector `c : Fin M → ZMod 2`. -/
def commutingProdOp {M : ℕ} (G : Fin M → UnsignedPauli ι) (c : Fin M → ZMod 2) : PauliOp ι :=
  (List.ofFn fun j : Fin M ↦ if c j = 0 then (1 : PauliOp ι) else (G j).toPauliOp).prod

theorem commutingProdOp_zero {M : ℕ} (G : Fin M → UnsignedPauli ι) :
    commutingProdOp G 0 = 1 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [commutingProdOp, List.ofFn_succ, List.prod_cons, Pi.zero_apply, ↓reduceIte,
      one_mul]
    exact ih (fun j ↦ G j.succ)

theorem commutingProdOp_fin_zero (G : Fin 0 → UnsignedPauli ι) (c : Fin 0 → ZMod 2) :
    commutingProdOp G c = 1 := by
  simp [commutingProdOp]

theorem commutingProdOp_succ {M : ℕ} (G : Fin (M + 1) → UnsignedPauli ι)
    (c : Fin (M + 1) → ZMod 2) :
    commutingProdOp G c =
      (if c 0 = 0 then (1 : PauliOp ι) else (G 0).toPauliOp) *
        commutingProdOp (fun j : Fin M ↦ G j.succ) (fun j : Fin M ↦ c j.succ) := by
  simp [commutingProdOp, List.ofFn_succ]

theorem commutingProdOp_single {M : ℕ} (G : Fin M → UnsignedPauli ι) (k : Fin M) :
    commutingProdOp G (Pi.single (M := fun _ ↦ ZMod 2) k 1) = (G k).toPauliOp := by
  induction M with
  | zero => exact k.elim0
  | succ M ih =>
    simp only [commutingProdOp, List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ ?_ k
    · have hzero :
          ∀ i : Fin M, (Pi.single (M := fun _ ↦ ZMod 2) (0 : Fin (M + 1)) 1) i.succ = 0 := by
        intro i; simp
      have htail :
          (List.ofFn fun i : Fin M ↦
            if (Pi.single (M := fun _ ↦ ZMod 2) (0 : Fin (M + 1)) 1) i.succ = 0 then
              (1 : PauliOp ι)
            else (G i.succ).toPauliOp).prod = 1 := by
        simp_rw [hzero]
        simpa only [commutingProdOp, Pi.zero_apply] using
          commutingProdOp_zero (fun i : Fin M ↦ G i.succ)
      rw [htail, mul_one]; simp
    · intro k'
      have h0 : (Pi.single (M := fun _ ↦ ZMod 2) k'.succ 1) 0 = 0 :=
        Pi.single_eq_of_ne (Fin.succ_ne_zero k').symm _
      have hsucc :
          ∀ i : Fin M, (Pi.single (M := fun _ ↦ ZMod 2) k'.succ 1) i.succ =
            Pi.single (M := fun _ ↦ ZMod 2) k' 1 i := by
        intro i
        by_cases h : i = k'
        · subst h; simp
        · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne ((Fin.succ_injective _).ne h)]
      simp only [h0, ↓reduceIte, one_mul]
      simp_rw [hsucc]
      exact ih (fun i : Fin M ↦ G i.succ) k'

theorem commute_commutingProdOp {M : ℕ} {G : Fin M → UnsignedPauli ι} {Q : PauliOp ι}
    (hQ : ∀ j, Commute (G j).toPauliOp Q) (c : Fin M → ZMod 2) :
    Commute (commutingProdOp G c) Q := by
  induction M with
  | zero => exact Commute.one_left Q
  | succ M ih =>
    simp only [commutingProdOp, List.ofFn_succ, List.prod_cons]
    refine Commute.mul_left ?_ (ih (fun j ↦ hQ j.succ) (fun j ↦ c j.succ))
    by_cases hc : c 0 = 0 <;> simp [hc, hQ 0]

theorem commutingProdOp_add {M : ℕ} {G : Fin M → UnsignedPauli ι}
    (hcomm : ∀ j₁ j₂, (G j₁).commutes (G j₂)) (c d : Fin M → ZMod 2) :
    commutingProdOp G (c + d) = commutingProdOp G c * commutingProdOp G d := by
  induction M with
  | zero => simp [commutingProdOp]
  | succ M ih =>
    have hsplit : ∀ f : Fin (M + 1) → ZMod 2,
        commutingProdOp G f =
          (if f 0 = 0 then (1 : PauliOp ι) else (G 0).toPauliOp) *
            commutingProdOp (fun i : Fin M ↦ G i.succ) (fun i ↦ f i.succ) := fun f ↦ by
      simp only [commutingProdOp, List.ofFn_succ, List.prod_cons]
    rw [hsplit (c + d), hsplit c, hsplit d]
    have htail :
        commutingProdOp (fun i : Fin M ↦ G i.succ) (fun i ↦ (c + d) i.succ) =
          commutingProdOp (fun i : Fin M ↦ G i.succ) (fun i ↦ c i.succ) *
            commutingProdOp (fun i : Fin M ↦ G i.succ) (fun i ↦ d i.succ) :=
      ih (fun j₁ j₂ ↦ hcomm j₁.succ j₂.succ) (fun j ↦ c j.succ) (fun j ↦ d j.succ)
    rw [htail]
    have hstep :
        (if (c + d) 0 = 0 then (1 : PauliOp ι) else (G 0).toPauliOp) =
          (if c 0 = 0 then 1 else (G 0).toPauliOp) *
            (if d 0 = 0 then 1 else (G 0).toPauliOp) := by
      dsimp only [Pi.add_apply]
      rcases zmod2_cases (c 0) with hc | hc <;> rcases zmod2_cases (d 0) with hd | hd
      · simp [hc, hd]
      · simp [hc, hd]
      · simp [hc, hd]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [hc, hd, h11, h10, UnsignedPauli.toPauliOp_mul_self (G 0)]
    have hctail :
        Commute (commutingProdOp (fun i : Fin M ↦ G i.succ) (fun i ↦ c i.succ))
          (if d 0 = 0 then (1 : PauliOp ι) else (G 0).toPauliOp) := by
      refine commute_commutingProdOp (fun j ↦ ?_) _
      by_cases hd0 : d 0 = 0
      · simp [hd0]
      · simp [hd0, UnsignedPauli.commutes_iff_commute.mp (hcomm j.succ 0)]
    rw [hstep, mul_assoc, ← mul_assoc (if d 0 = 0 then 1 else (G 0).toPauliOp), hctail.symm.eq]
    simp only [mul_assoc]

theorem isHermitianPauli_commutingProdOp {M : ℕ} {G : Fin M → UnsignedPauli ι}
    (hcomm : ∀ j₁ j₂, (G j₁).commutes (G j₂)) (c : Fin M → ZMod 2) :
    IsHermitianPauli (commutingProdOp G c) := by
  rw [isHermitianPauli_iff, ← commutingProdOp_add hcomm]
  have hcc : c + c = 0 := by ext j; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  rw [hcc, commutingProdOp_zero]

theorem symplecticVec_commutingProdOp {M : ℕ} (G : Fin M → UnsignedPauli ι)
    (c : Fin M → ZMod 2) :
    (commutingProdOp G c).symplecticVec = ∑ j : Fin M, c j • (G j).symplecticVec := by
  induction M with
  | zero => simp [commutingProdOp]
  | succ M ih =>
    have hsplit : commutingProdOp G c =
        (if c 0 = 0 then (1 : PauliOp ι) else (G 0).toPauliOp) *
          commutingProdOp (fun i : Fin M ↦ G i.succ) (fun i ↦ c i.succ) := by
      simp only [commutingProdOp, List.ofFn_succ, List.prod_cons]
    rw [hsplit, PauliOp.symplecticVec_mul, ih (fun i ↦ G i.succ) (fun i ↦ c i.succ),
      Fin.sum_univ_succ]
    rcases zmod2_cases (c 0) with hc | hc <;> simp [hc]

theorem ofPauliOp_commutingProdOp {M : ℕ} (G : Fin M → UnsignedPauli ι) (c : Fin M → ZMod 2) :
    UnsignedPauli.ofPauliOp (commutingProdOp G c) = commutingUnsignedProd G c := by
  apply UnsignedPauli.symplecticVec_injective
  rw [UnsignedPauli.symplecticVec_ofPauliOp, symplecticVec_commutingProdOp,
    symplecticVec_commutingUnsignedProd]

theorem commutingUnsignedProd_mem_closure {M : ℕ} {G : Fin M → UnsignedPauli ι}
    (hcomm : ∀ j₁ j₂, (G j₁).commutes (G j₂)) (c : Fin M → ZMod 2) :
    commutingUnsignedProd G c ∈ closureUnderInference (Set.range G) := by
  induction M with
  | zero =>
    have h1 : commutingUnsignedProd G c = 1 := by ext q <;> simp [commutingUnsignedProd]
    rw [h1]; exact one_mem_closureUnderInference _
  | succ M ih =>
    have hsplit : commutingUnsignedProd G c =
        (if c 0 = 0 then 1 else G 0).unsignedMul
          (commutingUnsignedProd (fun i : Fin M ↦ G i.succ) (fun i ↦ c i.succ)) := by
      ext q <;> simp only [commutingUnsignedProd, UnsignedPauli.xVec_unsignedMul,
        UnsignedPauli.zVec_unsignedMul, Pi.add_apply, Finset.sum_apply, Fin.sum_univ_succ] <;>
        rcases zmod2_cases (c 0) with h | h <;> simp [h]
    rw [hsplit]
    have htail_mem :
        commutingUnsignedProd (fun i : Fin M ↦ G i.succ) (fun i ↦ c i.succ) ∈
          closureUnderInference (Set.range G) :=
      closureUnderInference_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)
        (ih (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ c i.succ))
    have hhead_mem : (if c 0 = 0 then 1 else G 0) ∈ closureUnderInference (Set.range G) := by
      by_cases h : c 0 = 0
      · simp only [h, ↓reduceIte]; exact one_mem_closureUnderInference _
      · simp only [h, ↓reduceIte]; exact subset_closureUnderInference _ ⟨0, rfl⟩
    have hhead_comm : (if c 0 = 0 then 1 else G 0).commutes
        (commutingUnsignedProd (fun i : Fin M ↦ G i.succ) (fun i ↦ c i.succ)) := by
      rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
        symplecticVec_commutingUnsignedProd, UnsignedPauli.symplecticInner_sum_right]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [UnsignedPauli.symplecticInner_smul_right]
      have hc0 : (if c 0 = 0 then (1 : UnsignedPauli ι) else G 0).commutes (G i.succ) := by
        by_cases h : c 0 = 0
        · simp only [h, ↓reduceIte]; exact UnsignedPauli.commutes_one_left _
        · simp only [h, ↓reduceIte]; exact hcomm 0 i.succ
      rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hc0, mul_zero]
    exact unsignedMul_mem_closureUnderInference hhead_mem htail_mem hhead_comm

/-- Scalar sign $\prod_{j : c_j = 1} q_j$ of a commuting assignment `q : Fin M → ℝ` at `c`. -/
def assignProd {M : ℕ} (q : Fin M → ℝ) (c : Fin M → ZMod 2) : ℝ :=
  ∏ j : Fin M, if c j = 0 then 1 else q j

theorem assignProd_zero {M : ℕ} (q : Fin M → ℝ) : assignProd q 0 = 1 := by
  simp [assignProd]

omit [Fintype ι] in
theorem assignProd_fin_zero (q : Fin 0 → ℝ) (c : Fin 0 → ZMod 2) : assignProd q c = 1 := by
  simp [assignProd]

omit [Fintype ι] in
theorem assignProd_succ {M : ℕ} (q : Fin (M + 1) → ℝ) (c : Fin (M + 1) → ZMod 2) :
    assignProd q c =
      (if c 0 = 0 then (1 : ℝ) else q 0) *
        assignProd (fun j : Fin M ↦ q j.succ) (fun j : Fin M ↦ c j.succ) := by
  simp [assignProd, Fin.prod_univ_succ]

theorem assignProd_single {M : ℕ} (q : Fin M → ℝ) (k : Fin M) :
    assignProd q (Pi.single (M := fun _ ↦ ZMod 2) k 1) = q k := by
  rw [assignProd, Finset.prod_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro hc; exact (hc (Finset.mem_univ k)).elim

theorem assignProd_eq_one_or_neg_one {M : ℕ} {q : Fin M → ℝ}
    (hq : ∀ j, q j = 1 ∨ q j = -1) (c : Fin M → ZMod 2) :
    assignProd q c = 1 ∨ assignProd q c = -1 := by
  unfold assignProd
  refine Finset.prod_induction _ (fun x : ℝ ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · intro j _
    by_cases h : c j = 0
    · left; simp [h]
    · simpa [h] using hq j

theorem assignProd_add {M : ℕ} {q : Fin M → ℝ} (hq : ∀ j, q j = 1 ∨ q j = -1)
    (c d : Fin M → ZMod 2) :
    assignProd q (c + d) = assignProd q c * assignProd q d := by
  rw [assignProd, assignProd, assignProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsq : q j * q j = 1 := by rcases hq j with h | h <;> rw [h] <;> norm_num
  rcases zmod2_cases (c j) with hc | hc <;> rcases zmod2_cases (d j) with hd | hd
  · simp [hc, hd]
  · simp [hc, hd]
  · simp [hc, hd]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [hc, hd, h11, h10, hsq]

end Generators

/-- An **independent noncontextual generating decomposition**
$\mathcal{R} = G \cup \{A_1, \dots, A_N\}$ (`main.tex:128`, `main.tex:814`):
- `G : Fin M → UnsignedPauli ι` is a pairwise commuting, $\mathbb{F}_2$-linearly independent
  family generating the universal commuting subgroup $\overline{\mathcal{Z}}$;
- `A : Fin N → UnsignedPauli ι` is a pairwise anticommuting family of clique representatives;
- every `G j` commutes with every `A i`;
- no `A i` lies in the binary symplectic span of `G`. -/
structure NoncontextualGenerators (ι : Type*) [Fintype ι] where
  /-- Number of independent commuting generators $|G|$. -/
  M : ℕ
  /-- Number of anticommuting cliques $N$. -/
  N : ℕ
  /-- Independent commuting generators $G_1, \dots, G_M$. -/
  G : Fin M → UnsignedPauli ι
  /-- Pairwise anticommuting clique representatives $A_1, \dots, A_N$. -/
  A : Fin N → UnsignedPauli ι
  /-- The generators `G` pairwise commute. -/
  G_comm : ∀ j₁ j₂, (G j₁).commutes (G j₂)
  /-- The binary symplectic vectors of `G` are $\mathbb{F}_2$-linearly independent. -/
  G_indep : LinearIndependent (ZMod 2) (fun j ↦ (G j).symplecticVec)
  /-- The representatives `A` pairwise anticommute. -/
  A_anticomm : Pairwise fun i₁ i₂ ↦ ¬ (A i₁).commutes (A i₂)
  /-- Every `G j` commutes with every `A i`. -/
  GA_comm : ∀ j i, (G j).commutes (A i)
  /-- No `A i` belongs to the binary symplectic span of `G`. -/
  A_notMem_span : ∀ i,
    (A i).symplecticVec ∉ Submodule.span (ZMod 2) (Set.range fun j ↦ (G j).symplecticVec)

namespace NoncontextualGenerators

variable {ι : Type*} [Fintype ι] (gen : NoncontextualGenerators ι)

/-- The binary symplectic subspace $W = \mathrm{span}_{\mathbb{F}_2}(G)$. -/
def sympSpan : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun j ↦ (gen.G j).symplecticVec)

theorem A_notMem_sympSpan (i : Fin gen.N) : (gen.A i).symplecticVec ∉ gen.sympSpan :=
  gen.A_notMem_span i

/-- The full generating set $\mathcal{R} = G \cup \{A_1, \dots, A_N\}$. -/
def generatorSet : Set (UnsignedPauli ι) :=
  Set.range gen.G ∪ Set.range gen.A

theorem mem_generatorSet_iff {P : UnsignedPauli ι} :
    P ∈ gen.generatorSet ↔ (∃ j : Fin gen.M, gen.G j = P) ∨ (∃ i : Fin gen.N, gen.A i = P) := by
  exact Iff.rfl

/-- The generated inference closure $\langle G \rangle \cup \bigcup_i \langle G \rangle \cdot A_i$
expressed via `sympSpan`. -/
def generatedSet : Set (UnsignedPauli ι) :=
  {P | P.symplecticVec ∈ gen.sympSpan ∨
    ∃ i : Fin gen.N, (P.unsignedMul (gen.A i)).symplecticVec ∈ gen.sympSpan}

theorem mem_generatedSet_iff {P : UnsignedPauli ι} :
    P ∈ gen.generatedSet ↔
      P.symplecticVec ∈ gen.sympSpan ∨
        ∃ i : Fin gen.N, (P.unsignedMul (gen.A i)).symplecticVec ∈ gen.sympSpan := by
  exact Iff.rfl

theorem mem_sympSpan_iff {v : ι → ZMod 2 × ZMod 2} :
    v ∈ gen.sympSpan ↔
      ∃ c : Fin gen.M → ZMod 2, ∑ j : Fin gen.M, c j • (gen.G j).symplecticVec = v := by
  rw [sympSpan, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun j ↦ f j, by simpa [Finsupp.sum_fintype] using hf⟩
  · rintro ⟨c, hc⟩
    exact ⟨Finsupp.equivFunOnFinite.symm c, by simpa [Finsupp.sum_fintype] using hc⟩

/-- Uniqueness of coordinates in `sympSpan` by `G_indep`. -/
theorem coords_unique {c₁ c₂ : Fin gen.M → ZMod 2}
    (h : ∑ j, c₁ j • (gen.G j).symplecticVec = ∑ j, c₂ j • (gen.G j).symplecticVec) :
    c₁ = c₂ := by
  have hdiff : ∑ j, (c₁ j + c₂ j) • (gen.G j).symplecticVec = 0 := by
    have hsub : ∑ j, (c₁ j - c₂ j) • (gen.G j).symplecticVec = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    have hadd_eq : ∀ a b : ZMod 2, a + b = a - b := by decide
    simpa only [hadd_eq] using hsub
  have h0 := Fintype.linearIndependent_iff.mp gen.G_indep (fun j ↦ c₁ j + c₂ j) hdiff
  ext j
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (h0 j)

/-- Every element of `sympSpan` is symplectically orthogonal to every `A i`. -/
theorem sympSpan_orthogonal_A {v : ι → ZMod 2 × ZMod 2} (hv : v ∈ gen.sympSpan) (i : Fin gen.N) :
    PauliOp.symplecticInner v (gen.A i).symplecticVec = 0 := by
  obtain ⟨c, rfl⟩ := gen.mem_sympSpan_iff.mp hv
  rw [UnsignedPauli.symplecticInner_sum_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [UnsignedPauli.symplecticInner_smul_left,
    UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp (gen.GA_comm j i), mul_zero]

theorem sympSpan_orthogonal_sympSpan {u v : ι → ZMod 2 × ZMod 2}
    (hu : u ∈ gen.sympSpan) (hv : v ∈ gen.sympSpan) :
    PauliOp.symplecticInner u v = 0 := by
  obtain ⟨c, rfl⟩ := gen.mem_sympSpan_iff.mp hu
  obtain ⟨d, rfl⟩ := gen.mem_sympSpan_iff.mp hv
  rw [UnsignedPauli.symplecticInner_sum_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [UnsignedPauli.symplecticInner_smul_left, UnsignedPauli.symplecticInner_sum_right]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [UnsignedPauli.symplecticInner_smul_right,
    UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp (gen.G_comm j k), mul_zero]

/-- Disjointness between the commuting coset $\langle G \rangle$ and every clique coset
$\langle G \rangle \cdot A_i$. -/
theorem not_mem_sympSpan_and_coset (P : UnsignedPauli ι) (i : Fin gen.N) :
    ¬ (P.symplecticVec ∈ gen.sympSpan ∧
        (P.unsignedMul (gen.A i)).symplecticVec ∈ gen.sympSpan) := by
  rintro ⟨h1, h2⟩
  have hAi : (gen.A i).symplecticVec ∈ gen.sympSpan := by
    have hsum : P.symplecticVec + (P.unsignedMul (gen.A i)).symplecticVec =
        (gen.A i).symplecticVec := by
      rw [← UnsignedPauli.symplecticVec_unsignedMul, ← UnsignedPauli.unsignedMul_assoc,
        UnsignedPauli.unsignedMul_self, UnsignedPauli.one_unsignedMul]
    rw [← hsum]
    exact gen.sympSpan.add_mem h1 h2
  exact gen.A_notMem_span i hAi

/-- Uniqueness of the clique index `i` for any operator in a clique coset
$\langle G \rangle \cdot A_i$. -/
theorem coset_index_unique {P : UnsignedPauli ι} {i₁ i₂ : Fin gen.N}
    (h1 : (P.unsignedMul (gen.A i₁)).symplecticVec ∈ gen.sympSpan)
    (h2 : (P.unsignedMul (gen.A i₂)).symplecticVec ∈ gen.sympSpan) : i₁ = i₂ := by
  by_contra hne
  have hdiff : ((gen.A i₁).unsignedMul (gen.A i₂)).symplecticVec ∈ gen.sympSpan := by
    have heq : (P.unsignedMul (gen.A i₁)).symplecticVec +
        (P.unsignedMul (gen.A i₂)).symplecticVec =
        ((gen.A i₁).unsignedMul (gen.A i₂)).symplecticVec := by
      rw [← UnsignedPauli.symplecticVec_unsignedMul]
      congr 1
      ext q <;> simp only [UnsignedPauli.xVec_unsignedMul, UnsignedPauli.zVec_unsignedMul,
        Pi.add_apply] <;>
        exact (by decide : ∀ p a b : ZMod 2, (p + a) + (p + b) = a + b) _ _ _
    rw [← heq]
    exact gen.sympSpan.add_mem h1 h2
  have horth := gen.sympSpan_orthogonal_A hdiff i₁
  rw [UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.symplecticInner_add_left] at horth
  have hself : PauliOp.symplecticInner (gen.A i₁).symplecticVec (gen.A i₁).symplecticVec = 0 :=
    UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp (UnsignedPauli.commutes_refl _)
  rw [hself, zero_add] at horth
  exact gen.A_anticomm (Ne.symm hne)
    (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr horth)

/-- Shared helper: two commuting operators in clique cosets `i` and `k` must have `i = k`. -/
private theorem coset_index_eq_of_commutes {P Q : UnsignedPauli ι} {i k : Fin gen.N}
    (hPi : (P.unsignedMul (gen.A i)).symplecticVec ∈ gen.sympSpan)
    (hQk : (Q.unsignedMul (gen.A k)).symplecticVec ∈ gen.sympSpan)
    (hcomm : P.commutes Q) : i = k := by
  by_contra hne
  have hPeq : P.symplecticVec =
      (P.unsignedMul (gen.A i)).symplecticVec + (gen.A i).symplecticVec := by
    rw [← UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.unsignedMul_assoc,
      UnsignedPauli.unsignedMul_self, UnsignedPauli.unsignedMul_one]
  have hQeq : Q.symplecticVec =
      (Q.unsignedMul (gen.A k)).symplecticVec + (gen.A k).symplecticVec := by
    rw [← UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.unsignedMul_assoc,
      UnsignedPauli.unsignedMul_self, UnsignedPauli.unsignedMul_one]
  have hinner := UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp hcomm
  rw [hPeq, hQeq, UnsignedPauli.symplecticInner_add_left, UnsignedPauli.symplecticInner_add_right,
    UnsignedPauli.symplecticInner_add_right, gen.sympSpan_orthogonal_sympSpan hPi hQk,
    gen.sympSpan_orthogonal_A hPi k, PauliOp.symplecticInner_comm (gen.A i).symplecticVec,
    gen.sympSpan_orthogonal_A hQk i, zero_add, zero_add, zero_add] at hinner
  exact gen.A_anticomm hne (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr hinner)

omit [Fintype ι] in
private theorem unsignedMul_coset_cancel (P Q R : UnsignedPauli ι) :
    (P.unsignedMul Q).symplecticVec =
      (P.unsignedMul R).symplecticVec + (Q.unsignedMul R).symplecticVec := by
  rw [← UnsignedPauli.symplecticVec_unsignedMul]
  congr 1
  ext q <;> simp only [UnsignedPauli.xVec_unsignedMul, UnsignedPauli.zVec_unsignedMul,
    Pi.add_apply] <;>
    exact (by decide : ∀ p q r : ZMod 2, p + q = (p + r) + (q + r)) _ _ _

/-- Exact characterization of `closureUnderInference gen.generatorSet`: it equals
$\langle G \rangle \cup \bigcup_{i=1}^N (\langle G \rangle \cdot A_i)$. -/
theorem closureUnderInference_generatorSet_eq :
    closureUnderInference gen.generatorSet = gen.generatedSet := by
  apply Set.Subset.antisymm
  · refine closureUnderInference_minimal ?_ (Or.inl (by simp [gen.sympSpan.zero_mem])) ?_
    · rintro P (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · left; exact Submodule.subset_span ⟨j, rfl⟩
      · right; refine ⟨i, ?_⟩
        rw [UnsignedPauli.unsignedMul_self, UnsignedPauli.symplecticVec_one]
        exact gen.sympSpan.zero_mem
    · rintro P hP Q hQ hcomm
      rcases hP with hPg | ⟨i, hPi⟩ <;> rcases hQ with hQg | ⟨k, hQk⟩
      · left
        rw [UnsignedPauli.symplecticVec_unsignedMul]
        exact gen.sympSpan.add_mem hPg hQg
      · right
        refine ⟨k, ?_⟩
        rw [UnsignedPauli.unsignedMul_assoc, UnsignedPauli.symplecticVec_unsignedMul]
        exact gen.sympSpan.add_mem hPg hQk
      · right
        refine ⟨i, ?_⟩
        rw [UnsignedPauli.unsignedMul_comm P Q, UnsignedPauli.unsignedMul_assoc,
          UnsignedPauli.symplecticVec_unsignedMul]
        exact gen.sympSpan.add_mem hQg hPi
      · have hik : i = k := gen.coset_index_eq_of_commutes hPi hQk hcomm
        subst hik
        left
        rw [unsignedMul_coset_cancel P Q (gen.A i)]
        exact gen.sympSpan.add_mem hPi hQk
  · rintro P (hPg | ⟨i, hPi⟩)
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hPg
      have hPeq : P = commutingUnsignedProd gen.G c := by
        apply UnsignedPauli.symplecticVec_injective
        rw [symplecticVec_commutingUnsignedProd, hc]
      rw [hPeq]
      exact closureUnderInference_mono Set.subset_union_left
        (commutingUnsignedProd_mem_closure gen.G_comm c)
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hPi
      have hBeq : P.unsignedMul (gen.A i) = commutingUnsignedProd gen.G c := by
        apply UnsignedPauli.symplecticVec_injective
        rw [symplecticVec_commutingUnsignedProd, hc]
      have hPeq : P = (commutingUnsignedProd gen.G c).unsignedMul (gen.A i) := by
        rw [← hBeq, UnsignedPauli.unsignedMul_assoc, UnsignedPauli.unsignedMul_self,
          UnsignedPauli.unsignedMul_one]
      rw [hPeq]
      refine unsignedMul_mem_closureUnderInference
        (closureUnderInference_mono Set.subset_union_left
          (commutingUnsignedProd_mem_closure gen.G_comm c))
        (subset_closureUnderInference _ (Or.inr ⟨i, rfl⟩)) ?_
      rw [UnsignedPauli.commutes_iff_symplecticInner_eq_zero,
        symplecticVec_commutingUnsignedProd, hc]
      exact gen.sympSpan_orthogonal_A hPi i

/-- The generating set $\mathcal{R} = G \cup \{A_1, \dots, A_N\}$ is **independent**
(`main.tex:804-815`). -/
theorem isIndependent_generatorSet : IsIndependent gen.generatorSet := by
  intro X hX hXmem
  rcases hX with ⟨j₀, rfl⟩ | ⟨i₀, rfl⟩
  · let W' : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
      Submodule.span (ZMod 2)
        (Set.range fun j : {j : Fin gen.M // j ≠ j₀} ↦ (gen.G j.1).symplecticVec)
    let T : Set (UnsignedPauli ι) :=
      {P | P.symplecticVec ∈ W' ∨ ∃ i : Fin gen.N, (P.unsignedMul (gen.A i)).symplecticVec ∈ W'}
    have hW'_le : W' ≤ gen.sympSpan := Submodule.span_mono (by
      rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩)
    have hsub : closureUnderInference (gen.generatorSet \ {gen.G j₀}) ⊆ T := by
      refine closureUnderInference_minimal ?_ (Or.inl (by simp [W'.zero_mem])) ?_
      · rintro P ⟨⟨j, rfl⟩ | ⟨i, rfl⟩, hne⟩
        · left
          have hjj : j ≠ j₀ := fun h ↦ hne (by simp [h])
          exact Submodule.subset_span ⟨⟨j, hjj⟩, rfl⟩
        · right
          refine ⟨i, ?_⟩
          rw [UnsignedPauli.unsignedMul_self, UnsignedPauli.symplecticVec_one]
          exact W'.zero_mem
      · rintro P hP Q hQ hcomm
        rcases hP with hPg | ⟨i, hPi⟩ <;> rcases hQ with hQg | ⟨k, hQk⟩
        · left; rw [UnsignedPauli.symplecticVec_unsignedMul]; exact W'.add_mem hPg hQg
        · right; refine ⟨k, ?_⟩
          rw [UnsignedPauli.unsignedMul_assoc, UnsignedPauli.symplecticVec_unsignedMul]
          exact W'.add_mem hPg hQk
        · right; refine ⟨i, ?_⟩
          rw [UnsignedPauli.unsignedMul_comm P Q, UnsignedPauli.unsignedMul_assoc,
            UnsignedPauli.symplecticVec_unsignedMul]
          exact W'.add_mem hQg hPi
        · have hik : i = k := gen.coset_index_eq_of_commutes (hW'_le hPi) (hW'_le hQk) hcomm
          subst hik
          left
          rw [unsignedMul_coset_cancel P Q (gen.A i)]
          exact W'.add_mem hPi hQk
    rcases hsub hXmem with hmemW' | ⟨i, hmemA⟩
    · rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmemW'
      obtain ⟨f, hf⟩ := hmemW'
      let c : Fin gen.M → ZMod 2 := fun j ↦ if h : j = j₀ then 0 else f ⟨j, h⟩
      have hc : ∑ j : Fin gen.M, c j • (gen.G j).symplecticVec = (gen.G j₀).symplecticVec := by
        rw [← hf, Finsupp.sum_fintype _ _ (by intro; simp)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [c, ↓reduceDIte, zero_smul, zero_add]
        refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j // j ≠ j₀}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])
      have hsingle :
          ∑ j : Fin gen.M,
            (Pi.single (M := fun _ ↦ ZMod 2) j₀ 1 j) • (gen.G j).symplecticVec =
              (gen.G j₀).symplecticVec := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      have heq := gen.coords_unique (hc.trans hsingle.symm)
      have h01 := congrFun heq j₀
      simp only [c, ↓reduceDIte, Pi.single_eq_same] at h01
      exact (by decide : (0 : ZMod 2) ≠ 1) h01
    · exact gen.not_mem_sympSpan_and_coset (gen.G j₀) i
        ⟨Submodule.subset_span ⟨j₀, rfl⟩, hW'_le hmemA⟩
  · let T : Set (UnsignedPauli ι) :=
      {P | P.symplecticVec ∈ gen.sympSpan ∨
        ∃ i : Fin gen.N, i ≠ i₀ ∧ (P.unsignedMul (gen.A i)).symplecticVec ∈ gen.sympSpan}
    have hsub : closureUnderInference (gen.generatorSet \ {gen.A i₀}) ⊆ T := by
      refine closureUnderInference_minimal ?_ (Or.inl (by simp [gen.sympSpan.zero_mem])) ?_
      · rintro P ⟨⟨j, rfl⟩ | ⟨i, rfl⟩, hne⟩
        · left; exact Submodule.subset_span ⟨j, rfl⟩
        · right
          refine ⟨i, fun h ↦ hne (by simp [h]), ?_⟩
          rw [UnsignedPauli.unsignedMul_self, UnsignedPauli.symplecticVec_one]
          exact gen.sympSpan.zero_mem
      · rintro P hP Q hQ hcomm
        rcases hP with hPg | ⟨i, hi, hPi⟩ <;> rcases hQ with hQg | ⟨k, hk, hQk⟩
        · left; rw [UnsignedPauli.symplecticVec_unsignedMul]; exact gen.sympSpan.add_mem hPg hQg
        · right; refine ⟨k, hk, ?_⟩
          rw [UnsignedPauli.unsignedMul_assoc, UnsignedPauli.symplecticVec_unsignedMul]
          exact gen.sympSpan.add_mem hPg hQk
        · right; refine ⟨i, hi, ?_⟩
          rw [UnsignedPauli.unsignedMul_comm P Q, UnsignedPauli.unsignedMul_assoc,
            UnsignedPauli.symplecticVec_unsignedMul]
          exact gen.sympSpan.add_mem hQg hPi
        · have hik : i = k := gen.coset_index_eq_of_commutes hPi hQk hcomm
          subst hik
          left
          rw [unsignedMul_coset_cancel P Q (gen.A i)]
          exact gen.sympSpan.add_mem hPi hQk
    rcases hsub hXmem with hmemG | ⟨i, hi, hmemAi⟩
    · exact gen.A_notMem_span i₀ hmemG
    · have h0 : ((gen.A i₀).unsignedMul (gen.A i₀)).symplecticVec ∈ gen.sympSpan := by
        rw [UnsignedPauli.unsignedMul_self, UnsignedPauli.symplecticVec_one]
        exact gen.sympSpan.zero_mem
      exact hi (gen.coset_index_unique hmemAi h0)

/-- The `ZMod 2`-dimension of `gen.sympSpan` equals `gen.M`. -/
theorem finrank_sympSpan : Module.finrank (ZMod 2) gen.sympSpan = gen.M := by
  have h1 := finrank_span_eq_card gen.G_indep
  simp only [Fintype.card_fin] at h1
  exact h1

/-- The number of independent commuting generators satisfies $M \le n$. -/
theorem card_G_le : gen.M ≤ Fintype.card ι := by
  have hle_orth : gen.sympSpan ≤ PauliOp.symplecticBilin.orthogonal gen.sympSpan := by
    intro u hu v hv
    rw [PauliOp.symplecticBilin_apply]
    exact gen.sympSpan_orthogonal_sympSpan hv hu
  have hfin := Submodule.finrank_mono hle_orth
  rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin] at hfin
  have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]; omega
  rw [hV, gen.finrank_sympSpan] at hfin
  omega

/-- When at least one clique is present ($N \ge 1$), the number of commuting generators satisfies
$M < n$ (`main.tex:202`). -/
theorem card_G_lt_of_pos (hN : 0 < gen.N) : gen.M < Fintype.card ι := by
  have hle_orth : gen.sympSpan ≤ PauliOp.symplecticBilin.orthogonal gen.sympSpan := by
    intro u hu v hv
    rw [PauliOp.symplecticBilin_apply]
    exact gen.sympSpan_orthogonal_sympSpan hv hu
  have hlt : Module.finrank (ZMod 2) gen.sympSpan <
      Module.finrank (ZMod 2) (PauliOp.symplecticBilin.orthogonal gen.sympSpan) := by
    refine lt_of_le_of_ne (Submodule.finrank_mono hle_orth) fun heq ↦ ?_
    have hsub_eq := Submodule.eq_of_le_of_finrank_eq hle_orth heq
    have hA0_orth : (gen.A ⟨0, hN⟩).symplecticVec ∈
        PauliOp.symplecticBilin.orthogonal gen.sympSpan := by
      intro v hv
      rw [PauliOp.symplecticBilin_apply]
      exact gen.sympSpan_orthogonal_A hv ⟨0, hN⟩
    have hmem : (gen.A ⟨0, hN⟩).symplecticVec ∈ gen.sympSpan := by
      rw [hsub_eq]; exact hA0_orth
    exact gen.A_notMem_span ⟨0, hN⟩ hmem
  rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin] at hlt
  have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]; omega
  rw [hV, gen.finrank_sympSpan] at hlt
  omega

/-- Maximum number of anticommuting clique representatives: $N \le 2(n - M) + 1$. -/
theorem card_A_le : gen.N ≤ 2 * (Fintype.card ι - gen.M) + 1 := by
  by_cases hN : gen.N ≤ 1
  · omega
  · have hN2 : 2 ≤ gen.N := by omega
    let W := gen.sympSpan
    let Wperp := PauliOp.symplecticBilin.orthogonal W
    have hW_le : W ≤ Wperp := fun u hu v hv ↦ by
      rw [PauliOp.symplecticBilin_apply]; exact gen.sympSpan_orthogonal_sympSpan hv hu
    let last : Fin gen.N := ⟨gen.N - 1, by omega⟩
    let init (k : Fin (gen.N - 1)) : Fin gen.N := ⟨k.1, by omega⟩
    have hA_mem : ∀ i : Fin gen.N, (gen.A i).symplecticVec ∈ Wperp := fun i v hv ↦ by
      rw [PauliOp.symplecticBilin_apply]; exact gen.sympSpan_orthogonal_A hv i
    let Q := Wperp ⧸ (W.comap Wperp.subtype)
    let mkQ : Wperp →ₗ[ZMod 2] Q := Submodule.mkQ (W.comap Wperp.subtype)
    let vecs : Fin (gen.N - 1) → Q :=
      fun k ↦ mkQ ⟨(gen.A (init k)).symplecticVec, hA_mem (init k)⟩
    have hind : LinearIndependent (ZMod 2) vecs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum_mem : (∑ k : Fin (gen.N - 1), c k • (gen.A (init k)).symplecticVec) ∈ W := by
        have hker : (∑ k : Fin (gen.N - 1),
            c k • (⟨(gen.A (init k)).symplecticVec, hA_mem (init k)⟩ : Wperp)) ∈
            W.comap Wperp.subtype := by
          rw [← Submodule.ker_mkQ (W.comap Wperp.subtype), LinearMap.mem_ker, map_sum]
          simpa only [map_smul] using hc
        simpa [Submodule.mem_comap, Submodule.coe_sum] using hker
      have hsum_c : ∑ k : Fin (gen.N - 1), c k = 0 := by
        have horth := gen.sympSpan_orthogonal_A hsum_mem last
        rw [UnsignedPauli.symplecticInner_sum_left] at horth
        have hterm : ∀ k : Fin (gen.N - 1),
            PauliOp.symplecticInner (c k • (gen.A (init k)).symplecticVec)
              (gen.A last).symplecticVec = c k := fun k ↦ by
          rw [UnsignedPauli.symplecticInner_smul_left]
          have hne : init k ≠ last := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [init, last] at hv; omega
          have h1 : PauliOp.symplecticInner (gen.A (init k)).symplecticVec
              (gen.A last).symplecticVec = 1 :=
            (zmod2_cases _).resolve_left fun h0 ↦
              gen.A_anticomm hne (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr h0)
          rw [h1, mul_one]
        simpa only [hterm] using horth
      intro k₀
      have horth := gen.sympSpan_orthogonal_A hsum_mem (init k₀)
      rw [UnsignedPauli.symplecticInner_sum_left] at horth
      have hterm : ∀ k : Fin (gen.N - 1),
          PauliOp.symplecticInner (c k • (gen.A (init k)).symplecticVec)
            (gen.A (init k₀)).symplecticVec = if k = k₀ then 0 else c k := fun k ↦ by
        rw [UnsignedPauli.symplecticInner_smul_left]
        by_cases hk : k = k₀
        · subst hk
          simp [UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mp
            (UnsignedPauli.commutes_refl _)]
        · have hne : init k ≠ init k₀ := fun h ↦ hk (Fin.ext (by
            have hv := congrArg Fin.val h; exact hv))
          have h1 : PauliOp.symplecticInner (gen.A (init k)).symplecticVec
              (gen.A (init k₀)).symplecticVec = 1 :=
            (zmod2_cases _).resolve_left fun h0 ↦
              gen.A_anticomm hne (UnsignedPauli.commutes_iff_symplecticInner_eq_zero.mpr h0)
          simp [hk, h1]
      simp_rw [hterm] at horth
      have hadd : (∑ k : Fin (gen.N - 1), if k = k₀ then 0 else c k) + c k₀ =
          ∑ k : Fin (gen.N - 1), c k := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        have hfilt : Finset.univ.filter (fun k : Fin (gen.N - 1) ↦ ¬ k = k₀) =
            Finset.univ.erase k₀ := by ext k; simp [Finset.mem_erase]
        rw [hfilt, add_comm, Finset.add_sum_erase Finset.univ c (Finset.mem_univ k₀)]
      rw [horth, zero_add, hsum_c] at hadd
      exact hadd
    have hcard_le : gen.N - 1 ≤ Module.finrank (ZMod 2) Q := by
      have hle := hind.fintype_card_le_finrank
      simpa using hle
    have hQdim : Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) (W.comap Wperp.subtype) =
        Module.finrank (ZMod 2) Wperp :=
      Submodule.finrank_quotient_add_finrank (W.comap Wperp.subtype)
    have hWcomap : Module.finrank (ZMod 2) (W.comap Wperp.subtype) = gen.M := by
      have hmap : (W.comap Wperp.subtype).map Wperp.subtype = W := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW_le]
      calc Module.finrank (ZMod 2) (W.comap Wperp.subtype)
          = Module.finrank (ZMod 2) ((W.comap Wperp.subtype).map Wperp.subtype) :=
            (Submodule.finrank_map_subtype_eq Wperp (W.comap Wperp.subtype)).symm
        _ = Module.finrank (ZMod 2) W := by rw [hmap]
        _ = gen.M := gen.finrank_sympSpan
    have hWperp : Module.finrank (ZMod 2) Wperp = 2 * Fintype.card ι - gen.M := by
      rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin]
      have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Module.finrank_prod, Module.finrank_self]; omega
      rw [hV, gen.finrank_sympSpan]
    have hMle := gen.card_G_le
    omega

/-- **Parameter dimension bound (`main.tex:852`)**: for an $n$-qubit noncontextual Hamiltonian,
the total dimension $M + N$ of the classical state parameters $(\vec{q}, \vec{r})$ is at most
$2n + 1$. -/
theorem card_params_le : gen.M + gen.N ≤ 2 * Fintype.card ι + 1 := by
  have h1 := gen.card_A_le
  have h2 := gen.card_G_le
  omega

/-- Classical expectation value induced by parameters `(q, r)` on any operator `P` in
`closureUnderInference gen.generatorSet` (`main.tex:137`, Eq. `\label{objfn}`, `main.tex:840`). -/
def inducedExpect (q : Fin gen.M → ℝ) (r : Fin gen.N → ℝ) (P : UnsignedPauli ι) : ℝ := by
  classical
  exact if hG : P.symplecticVec ∈ gen.sympSpan then
    let c := (gen.mem_sympSpan_iff.mp hG).choose
    UnsignedPauli.hermitianSign (commutingProdOp gen.G c) * assignProd q c
  else if hA : ∃ i : Fin gen.N, (P.unsignedMul (gen.A i)).symplecticVec ∈ gen.sympSpan then
    let i := hA.choose
    let c := (gen.mem_sympSpan_iff.mp hA.choose_spec).choose
    UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) *
      assignProd q c * r i
  else 0

/-- Exact formula for `inducedExpect` on a commuting product `P = commutingUnsignedProd gen.G c`. -/
theorem inducedExpect_of_commuting {q : Fin gen.M → ℝ} {r : Fin gen.N → ℝ}
    {P : UnsignedPauli ι} {c : Fin gen.M → ZMod 2}
    (hc : ∑ j, c j • (gen.G j).symplecticVec = P.symplecticVec) :
    gen.inducedExpect q r P =
      UnsignedPauli.hermitianSign (commutingProdOp gen.G c) * assignProd q c := by
  have hG : P.symplecticVec ∈ gen.sympSpan := gen.mem_sympSpan_iff.mpr ⟨c, hc⟩
  unfold inducedExpect
  simp only [hG, ↓reduceDIte]
  have hceq : (gen.mem_sympSpan_iff.mp hG).choose = c :=
    gen.coords_unique ((gen.mem_sympSpan_iff.mp hG).choose_spec.trans hc.symm)
  rw [hceq]

/-- Exact formula for `inducedExpect` on a clique-coset element
`P.unsignedMul (gen.A i) = commutingUnsignedProd gen.G c`. -/
theorem inducedExpect_of_clique {q : Fin gen.M → ℝ} {r : Fin gen.N → ℝ}
    {P : UnsignedPauli ι} {i : Fin gen.N} {c : Fin gen.M → ZMod 2}
    (hc : ∑ j, c j • (gen.G j).symplecticVec = (P.unsignedMul (gen.A i)).symplecticVec) :
    gen.inducedExpect q r P =
      UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) *
        assignProd q c * r i := by
  have hPi : (P.unsignedMul (gen.A i)).symplecticVec ∈ gen.sympSpan :=
    gen.mem_sympSpan_iff.mpr ⟨c, hc⟩
  have hnotG : P.symplecticVec ∉ gen.sympSpan :=
    fun hG ↦ gen.not_mem_sympSpan_and_coset P i ⟨hG, hPi⟩
  have hA : ∃ k : Fin gen.N, (P.unsignedMul (gen.A k)).symplecticVec ∈ gen.sympSpan := ⟨i, hPi⟩
  unfold inducedExpect
  simp only [hnotG, hA, ↓reduceDIte]
  have hieq : hA.choose = i := gen.coset_index_unique hA.choose_spec hPi
  have hceq : (gen.mem_sympSpan_iff.mp hA.choose_spec).choose = c :=
    gen.coords_unique ((gen.mem_sympSpan_iff.mp hA.choose_spec).choose_spec.trans
      (by rw [hieq]; exact hc.symm))
  rw [hceq, hieq]

theorem inducedExpect_one (q : Fin gen.M → ℝ) (r : Fin gen.N → ℝ) :
    gen.inducedExpect q r 1 = 1 := by
  have h0 : ∑ j : Fin gen.M, (0 : Fin gen.M → ZMod 2) j • (gen.G j).symplecticVec =
      (1 : UnsignedPauli ι).symplecticVec := by simp
  rw [gen.inducedExpect_of_commuting h0, commutingProdOp_zero, UnsignedPauli.hermitianSign_one,
    assignProd_zero, mul_one]

theorem inducedExpect_G (q : Fin gen.M → ℝ) (r : Fin gen.N → ℝ) (j₀ : Fin gen.M) :
    gen.inducedExpect q r (gen.G j₀) = q j₀ := by
  have h1 :
      ∑ j : Fin gen.M,
        (Pi.single (M := fun _ ↦ ZMod 2) j₀ 1 j) • (gen.G j).symplecticVec =
          (gen.G j₀).symplecticVec := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  rw [gen.inducedExpect_of_commuting h1, commutingProdOp_single,
    UnsignedPauli.hermitianSign_toPauliOp, assignProd_single, one_mul]

theorem inducedExpect_A (q : Fin gen.M → ℝ) (r : Fin gen.N → ℝ) (i₀ : Fin gen.N) :
    gen.inducedExpect q r (gen.A i₀) = r i₀ := by
  have h0 : ∑ j : Fin gen.M, (0 : Fin gen.M → ZMod 2) j • (gen.G j).symplecticVec =
      ((gen.A i₀).unsignedMul (gen.A i₀)).symplecticVec := by simp
  rw [gen.inducedExpect_of_clique h0, commutingProdOp_zero, one_mul,
    UnsignedPauli.hermitianSign_toPauliOp, assignProd_zero, one_mul, one_mul]

/-- Matrix representation of `commutingProdOp gen.G c` in terms of `X.toMatrix`. -/
theorem toMatrix_commutingProdOp_eq {X : UnsignedPauli ι} {c : Fin gen.M → ZMod 2}
    (hc : ∑ j, c j • (gen.G j).symplecticVec = X.symplecticVec) :
    (commutingProdOp gen.G c).toMatrix =
      (UnsignedPauli.hermitianSign (commutingProdOp gen.G c) : ℂ) • X.toMatrix := by
  have hof : UnsignedPauli.ofPauliOp (commutingProdOp gen.G c) = X := by
    rw [ofPauliOp_commutingProdOp]
    exact UnsignedPauli.symplecticVec_injective (by rw [symplecticVec_commutingUnsignedProd, hc])
  simpa only [hof] using
    (isHermitianPauli_commutingProdOp gen.G_comm c).toMatrix_eq_hermitianSign

/-- Matrix representation of `commutingProdOp gen.G c * (gen.A i).toPauliOp` in terms of
`X.toMatrix`. -/
theorem toMatrix_commutingProdOp_mul_A_eq {X : UnsignedPauli ι} {i : Fin gen.N}
    {c : Fin gen.M → ZMod 2}
    (hc : ∑ j, c j • (gen.G j).symplecticVec = (X.unsignedMul (gen.A i)).symplecticVec) :
    (commutingProdOp gen.G c * (gen.A i).toPauliOp).toMatrix =
      (UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) : ℂ) •
        X.toMatrix := by
  have hH : IsHermitianPauli (commutingProdOp gen.G c * (gen.A i).toPauliOp) :=
    (isHermitianPauli_commutingProdOp gen.G_comm c).mul_commute
      (UnsignedPauli.isHermitianPauli_toPauliOp _)
      (commute_commutingProdOp (fun j ↦ UnsignedPauli.commutes_iff_commute.mp (gen.GA_comm j i)) c)
  have hof : UnsignedPauli.ofPauliOp (commutingProdOp gen.G c * (gen.A i).toPauliOp) = X := by
    apply UnsignedPauli.symplecticVec_injective
    rw [UnsignedPauli.symplecticVec_ofPauliOp, PauliOp.symplecticVec_mul,
      symplecticVec_commutingProdOp, hc, UnsignedPauli.symplecticVec_toPauliOp,
      ← UnsignedPauli.symplecticVec_unsignedMul, UnsignedPauli.unsignedMul_assoc,
      UnsignedPauli.unsignedMul_self, UnsignedPauli.unsignedMul_one]
  simpa only [hof] using hH.toMatrix_eq_hermitianSign

/-- Any `±1` assignment `(q, r)` to `G ∪ {A_1, ..., A_N}` yields a consistent valuation on
`closureUnderInference gen.generatorSet` (`main.tex:810`). -/
theorem isConsistentValuation_inducedExpect {q : Fin gen.M → ℝ} {r : Fin gen.N → ℝ}
    (hq : ∀ j, q j = 1 ∨ q j = -1) (hr : ∀ i, r i = 1 ∨ r i = -1) :
    IsConsistentValuation gen.generatorSet (gen.inducedExpect q r) := by
  classical
  have hval : ∀ P ∈ closureUnderInference gen.generatorSet,
      gen.inducedExpect q r P = 1 ∨ gen.inducedExpect q r P = -1 := by
    intro P hP
    rw [gen.closureUnderInference_generatorSet_eq] at hP
    rcases hP with hG | ⟨i, hAi⟩
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hG
      rw [gen.inducedExpect_of_commuting hc]
      rcases UnsignedPauli.hermitianSign_eq_one_or_neg_one
          (commutingProdOp gen.G c) with h1 | h1 <;>
        rcases assignProd_eq_one_or_neg_one hq c with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hAi
      rw [gen.inducedExpect_of_clique hc]
      rcases UnsignedPauli.hermitianSign_eq_one_or_neg_one
          (commutingProdOp gen.G c * (gen.A i).toPauliOp) with h1 | h1 <;>
        rcases assignProd_eq_one_or_neg_one hq c with h2 | h2 <;>
        rcases hr i with h3 | h3 <;>
        rw [h1, h2, h3] <;> norm_num
  refine ⟨hval, gen.inducedExpect_one q r, ?_⟩
  intro X hX Y hY hcomm
  rw [gen.closureUnderInference_generatorSet_eq] at hX hY
  have hsign_of_mat : ∀ (s₁ s₂ s₃ : ℝ),
      ((s₁ : ℂ) • X.toMatrix) * ((s₂ : ℂ) • Y.toMatrix) =
        (s₃ : ℂ) • (X.unsignedMul Y).toMatrix →
      s₃ = UnsignedPauli.commSign X Y * s₁ * s₂ := fun s₁ s₂ s₃ hmat ↦ by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      UnsignedPauli.toMatrix_mul_of_commutes hcomm, smul_smul] at hmat
    have htr := congrArg (fun M ↦ (M * (X.unsignedMul Y).toMatrix).trace) hmat
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, UnsignedPauli.toMatrix_mul_self,
      Matrix.trace_one, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at htr
    have hpow : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
    have heq := mul_right_cancel₀ hpow htr
    have hre : s₁ * s₂ * UnsignedPauli.commSign X Y = s₃ := by exact_mod_cast heq
    linarith
  rcases hX with hXG | ⟨i, hXi⟩ <;> rcases hY with hYG | ⟨k, hYk⟩
  · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hXG
    obtain ⟨d, hd⟩ := gen.mem_sympSpan_iff.mp hYG
    have hcd : ∑ j, (c + d) j • (gen.G j).symplecticVec = (X.unsignedMul Y).symplecticVec := by
      simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, hd,
        UnsignedPauli.symplecticVec_unsignedMul]
    rw [gen.inducedExpect_of_commuting hc, gen.inducedExpect_of_commuting hd,
      gen.inducedExpect_of_commuting hcd, assignProd_add hq]
    have hprod : ((UnsignedPauli.hermitianSign (commutingProdOp gen.G c) : ℂ) • X.toMatrix) *
        ((UnsignedPauli.hermitianSign (commutingProdOp gen.G d) : ℂ) • Y.toMatrix) =
        (UnsignedPauli.hermitianSign (commutingProdOp gen.G (c + d)) : ℂ) •
          (X.unsignedMul Y).toMatrix := by
      rw [← gen.toMatrix_commutingProdOp_eq hc, ← gen.toMatrix_commutingProdOp_eq hd,
        ← PauliOp.toMatrix_mul, ← commutingProdOp_add gen.G_comm,
        gen.toMatrix_commutingProdOp_eq hcd]
    rw [hsign_of_mat _ _ _ hprod]; ring
  · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hXG
    obtain ⟨d, hd⟩ := gen.mem_sympSpan_iff.mp hYk
    have hcd : ∑ j, (c + d) j • (gen.G j).symplecticVec =
        ((X.unsignedMul Y).unsignedMul (gen.A k)).symplecticVec := by
      simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, hd,
        UnsignedPauli.unsignedMul_assoc, UnsignedPauli.symplecticVec_unsignedMul]
    rw [gen.inducedExpect_of_commuting hc, gen.inducedExpect_of_clique hd,
      gen.inducedExpect_of_clique hcd, assignProd_add hq]
    have hprod : ((UnsignedPauli.hermitianSign (commutingProdOp gen.G c) : ℂ) • X.toMatrix) *
        ((UnsignedPauli.hermitianSign (commutingProdOp gen.G d * (gen.A k).toPauliOp) : ℂ) •
          Y.toMatrix) =
        (UnsignedPauli.hermitianSign (commutingProdOp gen.G (c + d) * (gen.A k).toPauliOp) : ℂ) •
          (X.unsignedMul Y).toMatrix := by
      rw [← gen.toMatrix_commutingProdOp_eq hc, ← gen.toMatrix_commutingProdOp_mul_A_eq hd,
        ← PauliOp.toMatrix_mul, ← mul_assoc, ← commutingProdOp_add gen.G_comm,
        gen.toMatrix_commutingProdOp_mul_A_eq hcd]
    rw [hsign_of_mat _ _ _ hprod]; ring
  · obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hXi
    obtain ⟨d, hd⟩ := gen.mem_sympSpan_iff.mp hYG
    have hcd : ∑ j, (c + d) j • (gen.G j).symplecticVec =
        ((X.unsignedMul Y).unsignedMul (gen.A i)).symplecticVec := by
      simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, hd]
      rw [← UnsignedPauli.symplecticVec_unsignedMul]
      congr 1
      rw [UnsignedPauli.unsignedMul_assoc, UnsignedPauli.unsignedMul_comm (gen.A i) Y,
        ← UnsignedPauli.unsignedMul_assoc]
    rw [gen.inducedExpect_of_clique hc, gen.inducedExpect_of_commuting hd,
      gen.inducedExpect_of_clique hcd, assignProd_add hq]
    have hprod :
        ((UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) : ℂ) •
          X.toMatrix) *
        ((UnsignedPauli.hermitianSign (commutingProdOp gen.G d) : ℂ) • Y.toMatrix) =
        (UnsignedPauli.hermitianSign (commutingProdOp gen.G (c + d) * (gen.A i).toPauliOp) : ℂ) •
          (X.unsignedMul Y).toMatrix := by
      rw [← gen.toMatrix_commutingProdOp_mul_A_eq hc, ← gen.toMatrix_commutingProdOp_eq hd,
        ← PauliOp.toMatrix_mul, mul_assoc,
        (commute_commutingProdOp (fun j ↦ UnsignedPauli.commutes_iff_commute.mp (gen.GA_comm j i))
          d).symm.eq,
        ← mul_assoc, ← commutingProdOp_add gen.G_comm, gen.toMatrix_commutingProdOp_mul_A_eq hcd]
    rw [hsign_of_mat _ _ _ hprod]; ring
  · have hik : i = k := gen.coset_index_eq_of_commutes hXi hYk hcomm
    subst hik
    obtain ⟨c, hc⟩ := gen.mem_sympSpan_iff.mp hXi
    obtain ⟨d, hd⟩ := gen.mem_sympSpan_iff.mp hYk
    have hcd : ∑ j, (c + d) j • (gen.G j).symplecticVec = (X.unsignedMul Y).symplecticVec := by
      simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, hd]
      exact (unsignedMul_coset_cancel X Y (gen.A i)).symm
    rw [gen.inducedExpect_of_clique hc, gen.inducedExpect_of_clique hd,
      gen.inducedExpect_of_commuting hcd, assignProd_add hq]
    have hprod :
        ((UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) : ℂ) •
          X.toMatrix) *
        ((UnsignedPauli.hermitianSign (commutingProdOp gen.G d * (gen.A i).toPauliOp) : ℂ) •
          Y.toMatrix) =
        (UnsignedPauli.hermitianSign (commutingProdOp gen.G (c + d)) : ℂ) •
          (X.unsignedMul Y).toMatrix := by
      rw [← gen.toMatrix_commutingProdOp_mul_A_eq hc, ← gen.toMatrix_commutingProdOp_mul_A_eq hd,
        ← PauliOp.toMatrix_mul]
      have hmul : (commutingProdOp gen.G c * (gen.A i).toPauliOp) *
          (commutingProdOp gen.G d * (gen.A i).toPauliOp) = commutingProdOp gen.G (c + d) := by
        calc (commutingProdOp gen.G c * (gen.A i).toPauliOp) *
              (commutingProdOp gen.G d * (gen.A i).toPauliOp)
            = commutingProdOp gen.G c * ((gen.A i).toPauliOp * commutingProdOp gen.G d) *
                (gen.A i).toPauliOp := by simp only [mul_assoc]
          _ = commutingProdOp gen.G c * (commutingProdOp gen.G d * (gen.A i).toPauliOp) *
                (gen.A i).toPauliOp := by
              rw [(commute_commutingProdOp
                (fun j ↦ UnsignedPauli.commutes_iff_commute.mp (gen.GA_comm j i)) d).symm.eq]
          _ = (commutingProdOp gen.G c * commutingProdOp gen.G d) *
                ((gen.A i).toPauliOp * (gen.A i).toPauliOp) := by simp only [mul_assoc]
          _ = commutingProdOp gen.G (c + d) := by
              rw [← commutingProdOp_add gen.G_comm, UnsignedPauli.toPauliOp_mul_self, mul_one]
      rw [hmul, gen.toMatrix_commutingProdOp_eq hcd]
    have hri_sq : r i * r i = 1 := by rcases hr i with h | h <;> rw [h] <;> norm_num
    rw [hsign_of_mat _ _ _ hprod]
    linear_combination
      -(UnsignedPauli.commSign X Y *
        UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) *
        UnsignedPauli.hermitianSign (commutingProdOp gen.G d * (gen.A i).toPauliOp) *
        assignProd q c * assignProd q d) * hri_sq

end NoncontextualGenerators

/-! ### 3. Classical noncontextual state parameters and objective function (`main.tex:135, 840`) -/

/-- **Noncontextual state parameters** $(\vec{q}, \vec{r})$ (`\label{noncon_params_def}`,
`main.tex:135`, `main.tex:843`) for a generating decomposition `gen`:
`q j ∈ {+1, -1}` for each commuting generator $G_j$, and when $N > 0$, $\sum_{i=1}^N r_i^2 = 1$. -/
structure NoncontextualState {ι : Type*} [Fintype ι] (gen : NoncontextualGenerators ι) where
  /-- Definite $\pm 1$ assignments $q_j$ to the commuting generators $G_j$. -/
  q : Fin gen.M → ℝ
  /-- Real coordinates $r_i$ for the anticommuting clique representatives $A_i$. -/
  r : Fin gen.N → ℝ
  /-- Each $q_j$ equals $+1$ or $-1$. -/
  q_pm_one : ∀ j, q j = 1 ∨ q j = -1
  /-- Unit-norm condition $|\vec{r}| = 1$ whenever $N > 0$. -/
  r_unit : 0 < gen.N → ∑ i : Fin gen.N, r i ^ 2 = 1

section NoncontextualModel

variable {ι : Type*} [Fintype ι]

namespace NoncontextualState

variable {gen : NoncontextualGenerators ι} (st : NoncontextualState gen)

/-- The rotated observable $\mathcal{A} = \sum_{i=1}^N r_i A_i$ (`\label{A_def}`,
`main.tex:145`). -/
def rotatedOp : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  rotatedAnticommutingOp gen.A st.r

/-- Expectation value assigned by the noncontextual state `st` to any
`P ∈ closureUnderInference`. -/
def expectPauli (P : UnsignedPauli ι) : ℝ :=
  gen.inducedExpect st.q st.r P

/-- Classical objective function $\langle H_{\mathrm{nc}} \rangle_{(\vec{q}, \vec{r})}$
(Eq. `\label{objfn}`, `main.tex:840`). -/
def objFn (H_nc : PauliHamiltonian ι) : ℝ :=
  ∑ P ∈ H_nc.terms, H_nc.coeff P * st.expectPauli P

theorem expectPauli_G (j : Fin gen.M) : st.expectPauli (gen.G j) = st.q j :=
  gen.inducedExpect_G st.q st.r j

theorem expectPauli_A (i : Fin gen.N) : st.expectPauli (gen.A i) = st.r i :=
  gen.inducedExpect_A st.q st.r i

theorem expectPauli_one : st.expectPauli 1 = 1 :=
  gen.inducedExpect_one st.q st.r

theorem expectPauli_of_commuting {P : UnsignedPauli ι} {c : Fin gen.M → ZMod 2}
    (hc : ∑ j, c j • (gen.G j).symplecticVec = P.symplecticVec) :
    st.expectPauli P =
      UnsignedPauli.hermitianSign (commutingProdOp gen.G c) * assignProd st.q c :=
  gen.inducedExpect_of_commuting hc

theorem expectPauli_of_clique {P : UnsignedPauli ι} {i : Fin gen.N} {c : Fin gen.M → ZMod 2}
    (hc : ∑ j, c j • (gen.G j).symplecticVec = (P.unsignedMul (gen.A i)).symplecticVec) :
    st.expectPauli P =
      UnsignedPauli.hermitianSign (commutingProdOp gen.G c * (gen.A i).toPauliOp) *
        assignProd st.q c * st.r i :=
  gen.inducedExpect_of_clique hc

theorem objFn_eq_sum (H_nc : PauliHamiltonian ι) :
    st.objFn H_nc = ∑ P ∈ H_nc.terms, H_nc.coeff P * st.expectPauli P := by rfl

theorem rotatedOp_eq_sum :
    st.rotatedOp = ∑ i : Fin gen.N, (st.r i : ℂ) • (gen.A i).toMatrix :=
  rotatedAnticommutingOp_eq_sum gen.A st.r

theorem rotatedOp_isHermitian : st.rotatedOp.IsHermitian :=
  rotatedAnticommutingOp_isHermitian gen.A st.r

theorem rotatedOp_mul_self [DecidableEq ι] (hN : 0 < gen.N) :
    st.rotatedOp * st.rotatedOp = 1 := by
  rw [rotatedOp, rotatedAnticommutingOp_mul_self gen.A_anticomm st.r, st.r_unit hN,
    Complex.ofReal_one, one_smul]

theorem stateExpect_rotatedOp_eq_one_iff [DecidableEq ι] (hN : 0 < gen.N)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    stateExpect st.rotatedOp ρ = 1 ↔ ∀ i : Fin gen.N, stateExpect (gen.A i).toMatrix ρ = st.r i :=
  stateExpect_rotatedAnticommutingOp_eq_one_iff gen.A_anticomm (st.r_unit hN) hρ

end NoncontextualState

end NoncontextualModel

end Papers.arxiv_2011_10027
