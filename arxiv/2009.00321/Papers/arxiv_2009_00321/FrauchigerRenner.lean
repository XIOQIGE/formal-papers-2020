module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Patrick Fraser, Nuriya Nurgalieva, Lídia del Rio, "Quantum epistemology and constructivism",
   arXiv:2009.00321v2, https://arxiv.org/abs/2009.00321,
   DOI: https://doi.org/10.1007/s10992-023-09717-4. Original paper copyright (c) 2020-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2009_00321.EpistemicLogic
public import Papers.arxiv_2009_00321.QuantumLogic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Frauchiger–Renner Theorem and Quantum Epistemic Axioms EQ, ES, EC

Formalization of Section 2.1 (Theorem 1 and the atomic epistemic axioms **EQ**, **ES**, **EC**)
of `arXiv:2009.00321v2`, coupled directly to the four-qubit Frauchiger–Renner Hardy state and
Born-rule calculations, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Atomic quantum epistemic axioms (`eqAxiom`, `esAxiom`, `ecAxiom`, `negEQ`, `negES`, `negEC`)**:
  exact Section 2.1 formulations restricted to atomic propositions $p$:
  $\mathbf{EQ}: p \to \Diamond K_\alpha p$,
  $\mathbf{ES}: \neg(K_\alpha p \land K_\alpha(\neg p))$, and
  $\mathbf{EC}: \neg(K_\alpha K_\beta p \land \neg K_\alpha p)$, together with their syntactic
  counter-instances.
- **Four-qubit Hardy state and Born-rule inferences (`FRHilbert`, `hardyState`, `frSubspace`,
  `bornProb_uOk_wOk`, `bornCondProbOne_uOk_bOne`, `bornCondProbOne_bOne_aOne`,
  `bornCondProbOne_aOne_wFail`, `mutuallyExclusive_wFail_wOk`)**: explicit unitary evolution to
  $|\psi\rangle_{RASB} = \frac{1}{\sqrt{3}}(|0000\rangle + |1100\rangle + |1111\rangle)$, exact
  post-selection Born probability $P(u = \mathrm{ok}, w = \mathrm{ok}) = 1/12 > 0$, exact Lüders
  conditional probability-one inferences $u = \mathrm{ok} \Rightarrow b = 1 \Rightarrow a = 1
  \Rightarrow w = \mathrm{fail}$, and orthogonality of $w = \mathrm{fail}$ and $w = \mathrm{ok}$.
- **Theorem 1 (`EpistemicModel`, `RealizesQuantumProtocol`, `frauchiger_renner_nogo`,
  `frauchiger_renner_exists_counterinstance`)**: multi-modal epistemic semantics for $\mathcal{L}$,
  pointwise soundness of $\Sigma$, the Frauchiger–Renner no-go theorem for **EQ** (retaining
  $\Diamond$), **ES**, and **EC** directly coupled to `hardyState`, and three pairwise sharpness
  witnesses (`exists_realizesFR_eq_es_dist_nck`, `exists_realizesFR_eq_ec`,
  `exists_realizesFR_es_ec`).

## Main declarations

- `Papers.arxiv_2009_00321.eqAxiom`, `Papers.arxiv_2009_00321.esAxiom`,
  `Papers.arxiv_2009_00321.ecAxiom`, `Papers.arxiv_2009_00321.negEQ`,
  `Papers.arxiv_2009_00321.negES`, `Papers.arxiv_2009_00321.negEC`: atomic quantum epistemic axioms
  and their counter-instance formulas.
- `Papers.arxiv_2009_00321.FRHilbert`, `Papers.arxiv_2009_00321.hardyState`,
  `Papers.arxiv_2009_00321.bornProb_uOk_wOk`,
  `Papers.arxiv_2009_00321.bornCondProbOne_uOk_bOne`,
  `Papers.arxiv_2009_00321.bornCondProbOne_bOne_aOne`,
  `Papers.arxiv_2009_00321.bornCondProbOne_aOne_wFail`: four-qubit Hardy state and Born-rule
  theorems.
- `Papers.arxiv_2009_00321.EpistemicModel`, `Papers.arxiv_2009_00321.RealizesQuantumProtocol`,
  `Papers.arxiv_2009_00321.frauchiger_renner_nogo`,
  `Papers.arxiv_2009_00321.frauchiger_renner_exists_counterinstance`: Theorem 1 and its
  counter-instance corollary.
-/

public section

namespace Papers.arxiv_2009_00321

universe u v w

/-! ### Atomic Quantum Epistemic Axioms EQ, ES, EC -/

section AtomicAxioms

variable {Agent : Type u} {Atom : Type v}

/-- Atomic quantum knowability axiom **EQ** (`arxiv.tex:182`): `p → ◇ K_α p`. Defined only on
atomic measurement-outcome propositions `p : Atom`. -/
@[expose] def eqAxiom (α : Agent) (p : Atom) : Formula Agent Atom :=
  (Formula.atom p).imp ((Formula.atom p).knows α).dia

/-- Atomic single-outcome consistency axiom **ES** (`arxiv.tex:182`):
`¬ (K_α p ∧ K_α (¬ p))`. Defined only on atomic propositions `p : Atom`. -/
@[expose] def esAxiom (α : Agent) (p : Atom) : Formula Agent Atom :=
  (((Formula.atom p).knows α).and ((Formula.atom p).neg.knows α)).neg

/-- Atomic multi-agent consistency axiom **EC** (`arxiv.tex:182`):
`¬ (K_α K_β p ∧ ¬ K_α p)`. Defined only on atomic propositions `p : Atom`. -/
@[expose] def ecAxiom (α β : Agent) (p : Atom) : Formula Agent Atom :=
  ((((Formula.atom p).knows β).knows α).and ((Formula.atom p).knows α).neg).neg

/-- Counter-instance formula $\neg\mathbf{EQ}$ (`arxiv.tex:315`): `¬ (p → ◇ K_α p)`. -/
@[expose] def negEQ (α : Agent) (p : Atom) : Formula Agent Atom :=
  (eqAxiom α p).neg

/-- Counter-instance formula $\neg\mathbf{ES}$ (`arxiv.tex:325`):
`¬¬ (K_α p ∧ K_α (¬ p))`. -/
@[expose] def negES (α : Agent) (p : Atom) : Formula Agent Atom :=
  (esAxiom α p).neg

/-- Counter-instance formula $\neg\mathbf{EC}$ (`arxiv.tex:336`):
`¬¬ (K_α K_β p ∧ ¬ K_α p)`. -/
@[expose] def negEC (α β : Agent) (p : Atom) : Formula Agent Atom :=
  (ecAxiom α β p).neg

end AtomicAxioms

/-! ### Four-Qubit Hilbert Space, Hardy State, and Born-Rule Calculations -/

section FourQubitHardyState

/-- The 16-dimensional four-qubit Hilbert space
$\mathcal{H}_R \otimes \mathcal{H}_A \otimes \mathcal{H}_S \otimes \mathcal{H}_B$
of the Frauchiger–Renner thought experiment. -/
abbrev FRHilbert : Type := EuclideanSpace ℂ (Fin 2 × Fin 2 × Fin 2 × Fin 2)

/-- Computational basis ket `|r⟩_R |a⟩_A |s⟩_S |b⟩_B` in `FRHilbert`. -/
noncomputable def ket (r a s b : Fin 2) : FRHilbert :=
  EuclideanSpace.single (r, a, s, b) 1

private lemma inner_ket_self (r a s b : Fin 2) :
    inner ℂ (ket r a s b) (ket r a s b) = 1 := by
  simp [ket]

private lemma inner_ket_of_ne {r a s b r' a' s' b' : Fin 2}
    (hne : (⟨r, a, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) ≠ ⟨r', a', s', b'⟩) :
    inner ℂ (ket r a s b) (ket r' a' s' b') = 0 := by
  simp [ket, EuclideanSpace.inner_single_left, hne]

private lemma ket_apply (r a s b : Fin 2) (j : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    ket r a s b j = if j = (r, a, s, b) then 1 else 0 := by
  by_cases h : j = (r, a, s, b)
  · subst h
    simp [ket, EuclideanSpace.single]
  · simp [ket, EuclideanSpace.single, h]

private lemma inner_ket_eq (r₁ a₁ s₁ b₁ r₂ a₂ s₂ b₂ : Fin 2) :
    inner ℂ (ket r₁ a₁ s₁ b₁) (ket r₂ a₂ s₂ b₂) =
      if (⟨r₁, a₁, s₁, b₁⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨r₂, a₂, s₂, b₂⟩ then 1 else 0 := by
  by_cases h : (⟨r₁, a₁, s₁, b₁⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨r₂, a₂, s₂, b₂⟩
  · cases h
    simpa using inner_ket_self r₁ a₁ s₁ b₁
  · simp [h, inner_ket_of_ne h]

/-- Entangled state of `R` and Alice's memory `A` after Alice measures `R` at `t = 1`:
`√(1/3) |0000⟩ + √(2/3) |1100⟩`. -/
noncomputable def stateAfterAliceMeas : FRHilbert :=
  (Real.sqrt (1 / 3) : ℂ) • ket 0 0 0 0 + (Real.sqrt (2 / 3) : ℂ) • ket 1 1 0 0

/-- Four-qubit state at `t = 1` after Alice prepares `S` in `|0⟩_S` (when `a = 0`) or
`(1 / √2)(|0⟩_S + |1⟩_S)` (when `a = 1`). -/
noncomputable def stateAfterAlicePrep : FRHilbert :=
  (Real.sqrt (1 / 3) : ℂ) • ket 0 0 0 0 +
    (Real.sqrt (2 / 3) : ℂ) • (((Real.sqrt 2 : ℂ)⁻¹) • (ket 1 1 0 0 + ket 1 1 1 0))

/-- Bob's `t = 2` memory-copying CNOT unitary `|r, a, s, b⟩ ↦ |r, a, s, b + s⟩` on `FRHilbert`. -/
noncomputable def bobMeasCNOT : FRHilbert →ₗ[ℂ] FRHilbert :=
  (PiLp.basisFun 2 ℂ (Fin 2 × Fin 2 × Fin 2 × Fin 2)).constr ℂ
    (fun idx : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦
      ket idx.1 idx.2.1 idx.2.2.1 (idx.2.2.2 + idx.2.2.1))

private lemma bobMeasCNOT_ket (r a s b : Fin 2) :
    bobMeasCNOT (ket r a s b) = ket r a s (b + s) := by
  have hket : ket r a s b = PiLp.basisFun 2 ℂ (Fin 2 × Fin 2 × Fin 2 × Fin 2) (r, a, s, b) := by
    ext j
    simp [ket, PiLp.basisFun_apply]
  rw [hket, bobMeasCNOT, Module.Basis.constr_basis]

/-- The global Frauchiger–Renner / Hardy state at `t = 2`:
`|\psi⟩_{RASB} = (1 / √3) (|0000⟩ + |1100⟩ + |1111⟩)`. -/
noncomputable def hardyState : FRHilbert :=
  ((Real.sqrt 3 : ℂ)⁻¹) • (ket 0 0 0 0 + ket 1 1 0 0 + ket 1 1 1 1)

/-- Ursula's `|fail⟩_{RA}` state paired with `|00⟩_{SB}`. -/
noncomputable def failRA_00 : FRHilbert :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket 0 0 0 0 + ket 1 1 0 0)

/-- Wigner's `|fail⟩_{SB}` state paired with `|11⟩_{RA}`. -/
noncomputable def failSB_11 : FRHilbert :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket 1 1 0 0 + ket 1 1 1 1)

/-- Joint post-selection unit state
`|ok⟩_{RA} |ok⟩_{SB} = (1 / 2)(|0000⟩ - |0011⟩ - |1100⟩ + |1111⟩)`. -/
noncomputable def okRA_okSB : FRHilbert :=
  (1 / 2 : ℂ) • (ket 0 0 0 0 - ket 0 0 1 1 - ket 1 1 0 0 + ket 1 1 1 1)

private lemma inv_sqrt3_mul_self :
    ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹)
      = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ))⁻¹ := (mul_inv _ _).symm
    _ = (3 : ℂ)⁻¹ := by rw [hsq]

private lemma sqrt2div3_mul_inv_sqrt2 :
    (Real.sqrt (2 / 3) : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 3 : ℂ)⁻¹ := by
  have hreal : Real.sqrt (2 / 3) * (Real.sqrt 2)⁻¹ = (Real.sqrt 3)⁻¹ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)), one_div]
  exact_mod_cast hreal

private lemma sqrt_one_div_three :
    (Real.sqrt (1 / 3) : ℂ) = (Real.sqrt 3 : ℂ)⁻¹ := by
  have hreal : Real.sqrt (1 / 3) = (Real.sqrt 3)⁻¹ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div]
  exact_mod_cast hreal

/-- Bob's `t = 2` CNOT measurement evolution sends `stateAfterAlicePrep` to `hardyState`. -/
theorem bobMeasCNOT_stateAfterAlicePrep_eq_hardyState :
    bobMeasCNOT stateAfterAlicePrep = hardyState := by
  simp only [stateAfterAlicePrep, hardyState, map_add, map_smul, bobMeasCNOT_ket,
    sqrt_one_div_three, smul_smul, sqrt2div3_mul_inv_sqrt2, smul_add]
  have h00 : (0 : Fin 2) + 0 = 0 := rfl
  have h01 : (0 : Fin 2) + 1 = 1 := rfl
  rw [h00, h01]
  abel

private lemma inner_ket_hardyState (r a s b : Fin 2) :
    inner ℂ (ket r a s b) hardyState =
      ((Real.sqrt 3 : ℂ)⁻¹) *
        ((if (⟨r, a, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨0, 0, 0, 0⟩ then 1 else 0) +
         (if (⟨r, a, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨1, 1, 0, 0⟩ then 1 else 0) +
         (if (⟨r, a, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨1, 1, 1, 1⟩ then 1 else 0)) := by
  simp only [hardyState, inner_smul_right, inner_add_right]
  congr 1
  have h1 : inner ℂ (ket r a s b) (ket 0 0 0 0) =
      if (⟨r, a, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨0, 0, 0, 0⟩ then 1 else 0 := by
    split_ifs with h
    · cases h; exact inner_ket_self _ _ _ _
    · exact inner_ket_of_ne h
  have h2 : inner ℂ (ket r a s b) (ket 1 1 0 0) =
      if (⟨r, a, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨1, 1, 0, 0⟩ then 1 else 0 := by
    split_ifs with h
    · cases h; exact inner_ket_self _ _ _ _
    · exact inner_ket_of_ne h
  have h3 : inner ℂ (ket r a s b) (ket 1 1 1 1) =
      if (⟨r, a, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) = ⟨1, 1, 1, 1⟩ then 1 else 0 := by
    split_ifs with h
    · cases h; exact inner_ket_self _ _ _ _
    · exact inner_ket_of_ne h
  rw [h1, h2, h3]

/-- Normalization of the global Hardy state: `⟨\psi_{RASB} | \psi_{RASB}⟩ = 1`. -/
theorem inner_hardyState_self : inner ℂ hardyState hardyState = 1 := by
  conv_lhs => arg 2; rw [hardyState]
  simp only [inner_smul_left, inner_add_left, inner_ket_hardyState, map_inv₀,
    Complex.conj_ofReal]
  norm_num
  calc
    (Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 3 : ℂ)⁻¹ + (Real.sqrt 3 : ℂ)⁻¹ + (Real.sqrt 3 : ℂ)⁻¹)
      = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) * 3 := by ring
    _ = 1 := by
      rw [inv_sqrt3_mul_self]
      norm_num

/-- Normalization of `okRA_okSB`: `‖okRA_okSB‖ = 1`. -/
theorem norm_okRA_okSB : ‖okRA_okSB‖ = 1 := by
  have hinner : inner ℂ okRA_okSB okRA_okSB = 1 := by
    simp only [okRA_okSB, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_ket_eq, map_div₀, map_one, map_ofNat]
    norm_num
  have hsq : ‖okRA_okSB‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
    exact Complex.ofReal_injective (by simpa using hinner)
  nlinarith [norm_nonneg okRA_okSB]

/-- First Hardy decomposition:
`|\psi⟩_{RASB} = √(2/3) |fail⟩_{RA} |00⟩_{SB} + (1/√3) |1111⟩`. -/
theorem hardyState_eq_failRA_decomp :
    hardyState =
      (Real.sqrt (2 / 3) : ℂ) • failRA_00 + ((Real.sqrt 3 : ℂ)⁻¹) • ket 1 1 1 1 := by
  simp only [hardyState, failRA_00, smul_smul, sqrt2div3_mul_inv_sqrt2, smul_add]

/-- Second Hardy decomposition:
`|\psi⟩_{RASB} = (1/√3) |0000⟩ + √(2/3) |11⟩_{RA} |fail⟩_{SB}`. -/
theorem hardyState_eq_failSB_decomp :
    hardyState =
      ((Real.sqrt 3 : ℂ)⁻¹) • ket 0 0 0 0 + (Real.sqrt (2 / 3) : ℂ) • failSB_11 := by
  simp only [hardyState, failSB_11, smul_smul, sqrt2div3_mul_inv_sqrt2, smul_add]
  abel

/-- Overlap amplitude `⟨ok_{RA} ok_{SB} | \psi_{RASB}⟩ = 1 / (2 √3)`. -/
theorem inner_okRA_okSB_hardyState :
    inner ℂ okRA_okSB hardyState = (1 / 2 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ := by
  simp only [okRA_okSB, inner_smul_left, inner_add_left, inner_sub_left, inner_ket_hardyState,
    map_div₀, map_one, map_ofNat]
  norm_num

/-- The four quantum agents of the Frauchiger–Renner thought experiment. -/
inductive FRAgent : Type
  | alice | bob | ursula | wigner
  deriving DecidableEq

/-- Measurement-outcome propositions in the Frauchiger–Renner thought experiment, including the
joint post-selected outcome `u = ok ∧ w = ok` (`uOkAndWOk`). -/
inductive FRProp : Type
  | aOne | bOne | uOk | wOk | wFail | uOkAndWOk
  deriving DecidableEq

/-- Projective measurement subspace `frSubspace p : Submodule ℂ FRHilbert` associated with each
Frauchiger–Renner measurement outcome `p : FRProp`. -/
noncomputable def frSubspace : FRProp → Submodule ℂ FRHilbert
  | .aOne => Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 × Fin 2 ↦ ket p.1 1 p.2.1 p.2.2)
  | .bOne => Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 × Fin 2 ↦ ket p.1 p.2.1 p.2.2 1)
  | .uOk => Submodule.span ℂ
      (Set.range fun p : Fin 2 × Fin 2 ↦ ket 0 0 p.1 p.2 - ket 1 1 p.1 p.2)
  | .wOk => Submodule.span ℂ
      (Set.range fun p : Fin 2 × Fin 2 ↦ ket p.1 p.2 0 0 - ket p.1 p.2 1 1)
  | .wFail => Submodule.span ℂ
      (Set.range fun p : Fin 2 × Fin 2 ↦ ket p.1 p.2 0 0 + ket p.1 p.2 1 1)
  | .uOkAndWOk =>
      Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 ↦ ket 0 0 p.1 p.2 - ket 1 1 p.1 p.2) ⊓
      Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 ↦ ket p.1 p.2 0 0 - ket p.1 p.2 1 1)

/-- The joint subspace `u = ok ∧ w = ok` is the intersection `frSubspace .uOk ⊓ frSubspace .wOk`.
-/
theorem frSubspace_uOkAndWOk_eq :
    frSubspace .uOkAndWOk = frSubspace .uOk ⊓ frSubspace .wOk := by
  unfold frSubspace
  rfl

private lemma mem_frSubspace_uOk_coords {v : FRHilbert} (hv : v ∈ frSubspace .uOk) :
    (∀ s b, v (0, 1, s, b) = 0 ∧ v (1, 0, s, b) = 0 ∧ v (1, 1, s, b) = -v (0, 0, s, b)) := by
  induction hv using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨⟨s₀, b₀⟩, rfl⟩
      intro s b
      simp [ket_apply]
  | zero =>
      intro s b
      simp
  | add x y _ _ ihx ihy =>
      intro s b
      obtain ⟨hx1, hx2, hx3⟩ := ihx s b
      obtain ⟨hy1, hy2, hy3⟩ := ihy s b
      simp only [PiLp.add_apply, hx1, hy1, hx2, hy2, hx3, hy3, add_zero, neg_add, and_self]
  | smul c x _ ihx =>
      intro s b
      obtain ⟨hx1, hx2, hx3⟩ := ihx s b
      simp only [PiLp.smul_apply, smul_eq_mul, hx1, hx2, hx3, mul_zero, mul_neg, and_self]

private lemma mem_frSubspace_wOk_coords {v : FRHilbert} (hv : v ∈ frSubspace .wOk) :
    (∀ r a, v (r, a, 0, 1) = 0 ∧ v (r, a, 1, 0) = 0 ∧ v (r, a, 1, 1) = -v (r, a, 0, 0)) := by
  induction hv using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨⟨r₀, a₀⟩, rfl⟩
      intro r a
      simp [ket_apply]
  | zero =>
      intro r a
      simp
  | add x y _ _ ihx ihy =>
      intro r a
      obtain ⟨hx1, hx2, hx3⟩ := ihx r a
      obtain ⟨hy1, hy2, hy3⟩ := ihy r a
      simp only [PiLp.add_apply, hx1, hy1, hx2, hy2, hx3, hy3, add_zero, neg_add, and_self]
  | smul c x _ ihx =>
      intro r a
      obtain ⟨hx1, hx2, hx3⟩ := ihx r a
      simp only [PiLp.smul_apply, smul_eq_mul, hx1, hx2, hx3, mul_zero, mul_neg, and_self]

/-- The joint measurement subspace `frSubspace .uOkAndWOk` is the 1-dimensional line spanned by
`okRA_okSB`. -/
theorem frSubspace_uOkAndWOk_eq_span :
    frSubspace .uOkAndWOk = Submodule.span ℂ ({okRA_okSB} : Set FRHilbert) := by
  apply le_antisymm
  · intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hu, hw⟩
    have huc := mem_frSubspace_uOk_coords hu
    have hwc := mem_frSubspace_wOk_coords hw
    rw [Submodule.mem_span_singleton]
    refine ⟨2 * v (0, 0, 0, 0), ?_⟩
    ext ⟨r, a, s, b⟩
    have h01 := (hwc 0 0).1
    have h10 := (hwc 0 0).2.1
    have h11 := (hwc 0 0).2.2
    have hu00 := (huc 0 0).2.2
    have hu11 := (huc 1 1).2.2
    fin_cases r <;> fin_cases a <;> fin_cases s <;> fin_cases b <;>
      dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [okRA_okSB, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
        ket_apply, Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_false, and_true,
        and_self, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add]
    · ring
    · simp [h01]
    · simp [h10]
    · rw [h11]; ring
    · simp [(huc 0 0).1]
    · simp [(huc 0 1).1]
    · simp [(huc 1 0).1]
    · simp [(huc 1 1).1]
    · simp [(huc 0 0).2.1]
    · simp [(huc 0 1).2.1]
    · simp [(huc 1 0).2.1]
    · simp [(huc 1 1).2.1]
    · rw [hu00]; ring
    · simp [(hwc 1 1).1]
    · simp [(hwc 1 1).2.1]
    · rw [hu11, h11]; ring
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have h1 : okRA_okSB =
          (1 / 2 : ℂ) • ((ket 0 0 0 0 - ket 1 1 0 0) - (ket 0 0 1 1 - ket 1 1 1 1)) := by
        simp only [okRA_okSB]
        congr 1
        abel
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨(0, 0), rfl⟩) (Submodule.subset_span ⟨(1, 1), rfl⟩))
    · have h2 : okRA_okSB =
          (1 / 2 : ℂ) • ((ket 0 0 0 0 - ket 0 0 1 1) - (ket 1 1 0 0 - ket 1 1 1 1)) := by
        simp only [okRA_okSB]
        congr 1
        abel
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨(0, 0), rfl⟩) (Submodule.subset_span ⟨(1, 1), rfl⟩))

/-- **Born-rule post-selection probability:**
$P(u = \mathrm{ok}, w = \mathrm{ok}) = \|P_{u=\mathrm{ok} \land w=\mathrm{ok}} |\psi\rangle\|^2
= 1/12$. -/
theorem bornProb_uOk_wOk :
    bornProb hardyState (frSubspace .uOkAndWOk) = 1 / 12 := by
  rw [bornProb_congr frSubspace_uOkAndWOk_eq_span hardyState,
    bornProb_span_singleton norm_okRA_okSB, inner_okRA_okSB_hardyState]
  have hreal : (1 / 2 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = (((1 / 2 : ℝ) * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.normSq_ofReal]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    (1 / 2 * (Real.sqrt 3)⁻¹) * (1 / 2 * (Real.sqrt 3)⁻¹)
      = (1 / 4) * ((Real.sqrt 3 * Real.sqrt 3)⁻¹) := by
          rw [mul_inv]
          ring
    _ = 1 / 12 := by
          rw [hsq]
          norm_num

/-- Strict positivity of the post-selected joint outcome probability:
`0 < bornProb hardyState (frSubspace .uOkAndWOk)`. -/
theorem bornProb_uOk_wOk_pos :
    0 < bornProb hardyState (frSubspace .uOkAndWOk) := by
  rw [bornProb_uOk_wOk]
  norm_num

private lemma starProjection_eq_of_mem_of_sub_orth {M : Submodule ℂ FRHilbert}
    {ψ v : FRHilbert} (hv : v ∈ M) (horth : ψ - v ∈ Mᗮ) :
    M.starProjection ψ = v := by
  have hzero : M.starProjection (ψ - v) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff M).mpr horth
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hv, sub_eq_zero] at hzero
  exact hzero

/-- **Ursula's conditional Born probability-one inference (`u = ok ⟹ b = 1`):**
$P(b = 1 \mid u = \mathrm{ok}, |\psi\rangle) = 1$. -/
theorem bornCondProbOne_uOk_bOne :
    BornCondProbOne hardyState (frSubspace .uOk) (frSubspace .bOne) := by
  let v : FRHilbert := -((2 * Real.sqrt 3 : ℂ)⁻¹) • (ket 0 0 1 1 - ket 1 1 1 1)
  have hv_uOk : v ∈ frSubspace .uOk :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1), rfl⟩)
  have horth : hardyState - v ∈ (frSubspace .uOk)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem g hg =>
        rcases hg with ⟨⟨s, b⟩, rfl⟩
        rw [inner_sub_right]
        fin_cases s <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · simp only [v, inner_smul_right, inner_sub_left, inner_sub_right,
            inner_ket_hardyState, inner_ket_eq]
          norm_num
        · simp only [v, inner_smul_right, inner_sub_left, inner_sub_right,
            inner_ket_hardyState, inner_ket_eq]
          norm_num
        · simp only [v, inner_smul_right, inner_sub_left, inner_sub_right,
            inner_ket_hardyState, inner_ket_eq]
          norm_num
        · simp only [v, inner_smul_right, inner_sub_left, inner_sub_right,
            inner_ket_hardyState, inner_ket_eq]
          norm_num
          ring
    | zero => exact inner_zero_left _
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
  have hproj : (frSubspace .uOk).starProjection hardyState = v :=
    starProjection_eq_of_mem_of_sub_orth hv_uOk horth
  refine ⟨?_, ?_⟩
  · rw [hproj]
    intro h0
    have hcoord := congrArg (fun x : FRHilbert ↦ x (0, 0, 1, 1)) h0
    simp only [v, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul, ket_apply, ↓reduceIte, Prod.mk.injEq, Fin.reduceEq, and_self, false_and,
      sub_zero, mul_one, neg_eq_zero, inv_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hcoord
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hcoord)
  · rw [hproj]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨(0, 0, 1), rfl⟩) (Submodule.subset_span ⟨(1, 1, 1), rfl⟩))

/-- **Bob's conditional Born probability-one inference (`b = 1 ⟹ a = 1`):**
$P(a = 1 \mid b = 1, |\psi\rangle) = 1$. -/
theorem bornCondProbOne_bOne_aOne :
    BornCondProbOne hardyState (frSubspace .bOne) (frSubspace .aOne) := by
  let v : FRHilbert := ((Real.sqrt 3 : ℂ)⁻¹) • ket 1 1 1 1
  have hv_bOne : v ∈ frSubspace .bOne :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1, 1), rfl⟩)
  have horth : hardyState - v ∈ (frSubspace .bOne)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem g hg =>
        rcases hg with ⟨⟨r, a, s⟩, rfl⟩
        have hdiff : hardyState - v =
            ((Real.sqrt 3 : ℂ)⁻¹) • (ket 0 0 0 0 + ket 1 1 0 0) := by
          simp only [hardyState, v, smul_add]
          abel
        rw [hdiff, inner_smul_right, inner_add_right,
          inner_ket_of_ne (fun h : (⟨r, a, s, 1⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) =
            ⟨0, 0, 0, 0⟩ ↦ by cases h),
          inner_ket_of_ne (fun h : (⟨r, a, s, 1⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) =
            ⟨1, 1, 0, 0⟩ ↦ by cases h),
          add_zero, mul_zero]
    | zero => exact inner_zero_left _
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
  have hproj : (frSubspace .bOne).starProjection hardyState = v :=
    starProjection_eq_of_mem_of_sub_orth hv_bOne horth
  refine ⟨?_, ?_⟩
  · rw [hproj]
    intro h0
    have hcoord := congrArg (fun x : FRHilbert ↦ x (1, 1, 1, 1)) h0
    simp only [v, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, ket_apply, ↓reduceIte,
      mul_one, inv_eq_zero] at hcoord
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hcoord)
  · rw [hproj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1, 1), rfl⟩)

/-- **Alice's conditional Born probability-one inference (`a = 1 ⟹ w = fail`):**
$P(w = \mathrm{fail} \mid a = 1, |\psi\rangle) = 1$. -/
theorem bornCondProbOne_aOne_wFail :
    BornCondProbOne hardyState (frSubspace .aOne) (frSubspace .wFail) := by
  let v : FRHilbert := ((Real.sqrt 3 : ℂ)⁻¹) • (ket 1 1 0 0 + ket 1 1 1 1)
  have hv_aOne : v ∈ frSubspace .aOne :=
    Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span ⟨(1, 0, 0), rfl⟩) (Submodule.subset_span ⟨(1, 1, 1), rfl⟩))
  have horth : hardyState - v ∈ (frSubspace .aOne)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem g hg =>
        rcases hg with ⟨⟨r, s, b⟩, rfl⟩
        have hdiff : hardyState - v = ((Real.sqrt 3 : ℂ)⁻¹) • ket 0 0 0 0 := by
          simp only [hardyState, v, smul_add]
          abel
        rw [hdiff, inner_smul_right,
          inner_ket_of_ne (fun h : (⟨r, 1, s, b⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) =
            ⟨0, 0, 0, 0⟩ ↦ by cases h),
          mul_zero]
    | zero => exact inner_zero_left _
    | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
  have hproj : (frSubspace .aOne).starProjection hardyState = v :=
    starProjection_eq_of_mem_of_sub_orth hv_aOne horth
  refine ⟨?_, ?_⟩
  · rw [hproj]
    intro h0
    have hcoord := congrArg (fun x : FRHilbert ↦ x (1, 1, 0, 0)) h0
    simp only [v, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul, ket_apply,
      ↓reduceIte, Prod.mk.injEq, Fin.reduceEq, and_false, add_zero, mul_one,
      inv_eq_zero] at hcoord
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hcoord)
  · rw [hproj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1), rfl⟩)

/-- **Mutual exclusivity of Wigner's outcomes:** `w = fail` and `w = ok` are orthogonal subspaces
(`MutuallyExclusive (frSubspace .wFail) (frSubspace .wOk)`). -/
theorem mutuallyExclusive_wFail_wOk :
    MutuallyExclusive (frSubspace .wFail) (frSubspace .wOk) := by
  apply mutuallyExclusive_of_le_orthogonal
  dsimp only [frSubspace]
  rw [Submodule.span_le]
  rintro _ ⟨⟨r, a⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨⟨r', a'⟩, rfl⟩
      by_cases hra : (⟨r, a⟩ : Fin 2 × Fin 2) = ⟨r', a'⟩
      · cases hra
        simp only [inner_add_right, inner_sub_left, inner_ket_self,
          inner_ket_of_ne (fun h : (⟨r, a, 0, 0⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) =
            ⟨r, a, 1, 1⟩ ↦ by cases h),
          inner_ket_of_ne (fun h : (⟨r, a, 1, 1⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) =
            ⟨r, a, 0, 0⟩ ↦ by cases h),
          sub_zero, zero_sub]
        ring
      · have hne1 : (⟨r', a', 0, 0⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) ≠ ⟨r, a, 0, 0⟩ :=
          fun h ↦ hra (by cases h; rfl)
        have hne2 : (⟨r', a', 0, 0⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) ≠ ⟨r, a, 1, 1⟩ :=
          fun h ↦ by cases h
        have hne3 : (⟨r', a', 1, 1⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) ≠ ⟨r, a, 0, 0⟩ :=
          fun h ↦ by cases h
        have hne4 : (⟨r', a', 1, 1⟩ : Fin 2 × Fin 2 × Fin 2 × Fin 2) ≠ ⟨r, a, 1, 1⟩ :=
          fun h ↦ hra (by cases h; rfl)
        simp only [inner_add_right, inner_sub_left, inner_ket_of_ne hne1, inner_ket_of_ne hne2,
          inner_ket_of_ne hne3, inner_ket_of_ne hne4, sub_self, add_zero]
  | zero => exact inner_zero_left _
  | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]

/-- Every Frauchiger–Renner measurement subspace is nontrivial (`≠ ⊥`). -/
theorem frSubspace_ne_bot (p : FRProp) : frSubspace p ≠ ⊥ := by
  intro hbot
  cases p with
  | aOne =>
      have hmem : ket 0 1 0 0 ∈ frSubspace .aOne := Submodule.subset_span ⟨(0, 0, 0), rfl⟩
      rw [hbot] at hmem
      have h0 := congrArg (fun x : FRHilbert ↦ x (0, 1, 0, 0)) hmem
      simp [ket_apply] at h0
  | bOne =>
      have hmem : ket 0 0 0 1 ∈ frSubspace .bOne := Submodule.subset_span ⟨(0, 0, 0), rfl⟩
      rw [hbot] at hmem
      have h0 := congrArg (fun x : FRHilbert ↦ x (0, 0, 0, 1)) hmem
      simp [ket_apply] at h0
  | uOk =>
      have hmem : ket 0 0 0 0 - ket 1 1 0 0 ∈ frSubspace .uOk :=
        Submodule.subset_span ⟨(0, 0), rfl⟩
      rw [hbot] at hmem
      have h0 := congrArg (fun x : FRHilbert ↦ x (0, 0, 0, 0)) hmem
      simp [ket_apply] at h0
  | wOk =>
      have hmem : ket 0 0 0 0 - ket 0 0 1 1 ∈ frSubspace .wOk :=
        Submodule.subset_span ⟨(0, 0), rfl⟩
      rw [hbot] at hmem
      have h0 := congrArg (fun x : FRHilbert ↦ x (0, 0, 0, 0)) hmem
      simp [ket_apply] at h0
  | wFail =>
      have hmem : ket 0 0 0 0 + ket 0 0 1 1 ∈ frSubspace .wFail :=
        Submodule.subset_span ⟨(0, 0), rfl⟩
      rw [hbot] at hmem
      have h0 := congrArg (fun x : FRHilbert ↦ x (0, 0, 0, 0)) hmem
      simp [ket_apply] at h0
  | uOkAndWOk =>
      have hmem : okRA_okSB ∈ frSubspace .uOkAndWOk := by
        rw [frSubspace_uOkAndWOk_eq_span]
        exact Submodule.subset_span rfl
      rw [hbot] at hmem
      have h0 := congrArg (fun x : FRHilbert ↦ x (0, 0, 0, 0)) hmem
      simp [okRA_okSB, ket_apply] at h0

end FourQubitHardyState

/-! ### Multi-Modal Epistemic Models and Theorem 1 (`thm:FR`) -/

section EpistemicModelsAndFR

/-- Multi-modal epistemic structure `(W, rel, val, knows)` interpreting $\mathcal{L}$ over possible
worlds `W`. -/
structure EpistemicModel (Agent : Type u) (Atom : Type v) (W : Type w) where
  /-- Alethic accessibility relation for `□` and `◇`. -/
  rel : W → W → Prop
  /-- Propositional valuation for atomic propositions. -/
  val : Atom → Set W
  /-- Epistemic truth sets for `K_α φ`. -/
  knows : Agent → Formula Agent Atom → Set W

namespace EpistemicModel

variable {Agent : Type u} {Atom : Type v} {W : Type w}

/-- Structural satisfaction `M.Sat w φ` of an $\mathcal{L}$-formula `φ` at world `w`. -/
@[expose] def Sat (M : EpistemicModel Agent Atom W) (w : W) : Formula Agent Atom → Prop
  | .atom p => w ∈ M.val p
  | .neg φ => ¬ M.Sat w φ
  | .imp φ ψ => M.Sat w φ → M.Sat w ψ
  | .and φ ψ => M.Sat w φ ∧ M.Sat w ψ
  | .or φ ψ => M.Sat w φ ∨ M.Sat w ψ
  | .box φ => ∀ u, M.rel w u → M.Sat u φ
  | .dia φ => ∃ u, M.rel w u ∧ M.Sat u φ
  | .knows α φ => w ∈ M.knows α φ

/-- Global validity `M.Valid φ` of an $\mathcal{L}$-formula across all worlds of `M`. -/
@[expose] def Valid (M : EpistemicModel Agent Atom W) (φ : Formula Agent Atom) : Prop :=
  ∀ w : W, M.Sat w φ

/-- Validity of a theory `Γ : Set (Formula Agent Atom)` in `M`. -/
@[expose] def Validates (M : EpistemicModel Agent Atom W) (Γ : Set (Formula Agent Atom)) : Prop :=
  ∀ φ ∈ Γ, M.Valid φ

/-- Model satisfaction of atomic axiom **EQ** (`p → ◇ K_α p`). -/
@[expose] def SatisfiesEQ (M : EpistemicModel Agent Atom W) : Prop :=
  ∀ (α : Agent) (p : Atom), M.Valid (eqAxiom α p)

/-- Model satisfaction of atomic axiom **ES** (`¬ (K_α p ∧ K_α (¬ p))`). -/
@[expose] def SatisfiesES (M : EpistemicModel Agent Atom W) : Prop :=
  ∀ (α : Agent) (p : Atom), M.Valid (esAxiom α p)

/-- Model satisfaction of atomic axiom **EC** (`¬ (K_α K_β p ∧ ¬ K_α p)`). -/
@[expose] def SatisfiesEC (M : EpistemicModel Agent Atom W) : Prop :=
  ∀ (α β : Agent) (p : Atom), M.Valid (ecAxiom α β p)

/-- Pointwise soundness of $\Sigma$ at any world `w` of an `EpistemicModel` (no modal axioms or
necessitation are present in $\Sigma$). -/
theorem sigmaDerives_sat_sound (M : EpistemicModel Agent Atom W) (w : W)
    {Γ : Set (Formula Agent Atom)} {φ : Formula Agent Atom}
    (hΓ : ∀ θ ∈ Γ, M.Sat w θ) (h : SigmaDerives Γ φ) : M.Sat w φ := by
  let V : HeytingValuation Agent Atom Prop :=
    { eval := M.Sat w
      eval_neg := fun _ ↦ rfl
      eval_imp := fun _ _ ↦ rfl
      eval_and := fun _ _ ↦ rfl
      eval_or := fun _ _ ↦ rfl }
  have htop : V.eval φ = ⊤ :=
    sigmaDerives_heyting_sound V (fun θ hθ ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hΓ θ hθ⟩) h
  exact htop.mpr trivial

/-- Any theory satisfiable at some world `w` of an `EpistemicModel` is consistent in $\Sigma$. -/
theorem not_sigmaInconsistent_of_sat (M : EpistemicModel Agent Atom W) (w : W)
    {Γ : Set (Formula Agent Atom)} (hΓ : ∀ θ ∈ Γ, M.Sat w θ) :
    ¬ SigmaInconsistent Γ := by
  rintro ⟨χ, hχ⟩
  have hsat := M.sigmaDerives_sat_sound w hΓ hχ
  exact hsat.2 hsat.1

end EpistemicModel

/-- Epistemic realization of the quantum-mechanical Frauchiger–Renner protocol for a global
four-qubit state `ψ : FRHilbert`, coupling world-level propositions and agent knowledge directly to
`bornProb ψ`, subspace inclusion `≤`, `MutuallyExclusive`, and Lüders conditional probability one
`BornCondProbOne ψ`. -/
structure RealizesQuantumProtocol (ψ : FRHilbert) {W : Type w}
    (M : EpistemicModel FRAgent FRProp W) : Prop where
  /-- Any measurement outcome with strictly positive Born probability in `ψ` obtains at some world.
  -/
  realizes_pos_prob :
    ∀ p : FRProp, 0 < bornProb ψ (frSubspace p) → ∃ w : W, M.Sat w (.atom p)
  /-- Knowledge respects quantum subspace entailment `frSubspace p ≤ frSubspace q`. -/
  subspace_entails :
    ∀ (α : FRAgent) (p q : FRProp) (w : W),
      frSubspace p ≤ frSubspace q →
        M.Sat w ((Formula.atom p).knows α) → M.Sat w ((Formula.atom q).knows α)
  /-- Knowledge respects orthogonal mutual exclusivity of measurement outcomes. -/
  exclusive_entails :
    ∀ (α : FRAgent) (p q : FRProp) (w : W),
      MutuallyExclusive (frSubspace p) (frSubspace q) →
        M.Sat w ((Formula.atom p).knows α) → M.Sat w ((Formula.atom q).neg.knows α)
  /-- Whenever the Lüders conditional Born probability of `q` given `p` in `ψ` is `1`, an agent
  knowing `p` knows via quantum theory that another agent infers `q`. -/
  cond_prob_one :
    ∀ (α β : FRAgent) (p q : FRProp) (w : W),
      BornCondProbOne ψ (frSubspace p) (frSubspace q) →
        M.Sat w ((Formula.atom p).knows α) →
          M.Sat w (((Formula.atom q).knows β).knows α)

/-- **Theorem 1 (`thm:FR`, Frauchiger–Renner no-go theorem):** In any epistemic realization of the
four-qubit Hardy-state protocol `RealizesQuantumProtocol hardyState M`, the atomic axioms **EQ**
(retaining the possibility modality $\Diamond$), **ES**, and **EC** cannot all hold simultaneously.
-/
theorem frauchiger_renner_nogo {W : Type w} (M : EpistemicModel FRAgent FRProp W)
    (hFR : RealizesQuantumProtocol hardyState M) :
    ¬ (M.SatisfiesEQ ∧ M.SatisfiesES ∧ M.SatisfiesEC) := by
  rintro ⟨hEQ, hES, hEC⟩
  -- Step 1: Post-selected joint outcome (u = ok, w = ok) has Born probability 1/12 > 0
  obtain ⟨w₀, hw₀⟩ := hFR.realizes_pos_prob .uOkAndWOk bornProb_uOk_wOk_pos
  -- Step 2: Apply EQ (with ◇) to obtain an accessible world w₁ where Wigner knows (u = ok, w = ok)
  obtain ⟨w₁, _, hkW_joint⟩ := hEQ .wigner .uOkAndWOk w₀ hw₀
  -- Step 3: Extract Wigner's knowledge of u = ok and w = ok by subspace inclusion
  have hkW_uOk : M.Sat w₁ ((Formula.atom .uOk).knows .wigner) :=
    hFR.subspace_entails .wigner .uOkAndWOk .uOk w₁ inf_le_left hkW_joint
  have hkW_wOk : M.Sat w₁ ((Formula.atom .wOk).knows .wigner) :=
    hFR.subspace_entails .wigner .uOkAndWOk .wOk w₁ inf_le_right hkW_joint
  -- Step 4: Chain Lüders conditional Born-1 inferences on hardyState using EC
  have hkW_kB_bOne : M.Sat w₁ (((Formula.atom .bOne).knows .bob).knows .wigner) :=
    hFR.cond_prob_one .wigner .bob .uOk .bOne w₁ bornCondProbOne_uOk_bOne hkW_uOk
  have hkW_bOne : M.Sat w₁ ((Formula.atom .bOne).knows .wigner) := by
    by_contra hn
    exact hEC .wigner .bob .bOne w₁ ⟨hkW_kB_bOne, hn⟩
  have hkW_kA_aOne : M.Sat w₁ (((Formula.atom .aOne).knows .alice).knows .wigner) :=
    hFR.cond_prob_one .wigner .alice .bOne .aOne w₁ bornCondProbOne_bOne_aOne hkW_bOne
  have hkW_aOne : M.Sat w₁ ((Formula.atom .aOne).knows .wigner) := by
    by_contra hn
    exact hEC .wigner .alice .aOne w₁ ⟨hkW_kA_aOne, hn⟩
  have hkW_kW_wFail : M.Sat w₁ (((Formula.atom .wFail).knows .wigner).knows .wigner) :=
    hFR.cond_prob_one .wigner .wigner .aOne .wFail w₁ bornCondProbOne_aOne_wFail hkW_aOne
  have hkW_wFail : M.Sat w₁ ((Formula.atom .wFail).knows .wigner) := by
    by_contra hn
    exact hEC .wigner .wigner .wFail w₁ ⟨hkW_kW_wFail, hn⟩
  -- Step 5: Mutual exclusivity of w = fail and w = ok yields K_W(¬ (w = ok)), contradicting ES
  have hkW_not_wOk : M.Sat w₁ ((Formula.atom .wOk).neg.knows .wigner) :=
    hFR.exclusive_entails .wigner .wFail .wOk w₁ mutuallyExclusive_wFail_wOk hkW_wFail
  exact hES .wigner .wOk w₁ ⟨hkW_wOk, hkW_not_wOk⟩

/-- **Counter-instance form of Theorem 1 (`arxiv.tex:179-185`):** Every epistemic realization of
the Hardy-state protocol witnesses a counter-instance to at least one of **EQ**, **ES**, or **EC**
at some world `w` for some agents `α, β` and atomic measurement proposition `p`. -/
theorem frauchiger_renner_exists_counterinstance {W : Type w}
    (M : EpistemicModel FRAgent FRProp W)
    (hFR : RealizesQuantumProtocol hardyState M) :
    ∃ (α β : FRAgent) (p : FRProp) (w : W),
      M.Sat w (negEQ α p) ∨ M.Sat w (negES α p) ∨ M.Sat w (negEC α β p) := by
  have hno := frauchiger_renner_nogo M hFR
  by_contra hall
  apply hno
  refine ⟨?_, ?_, ?_⟩
  · intro α p w
    by_contra hneg
    exact hall ⟨α, α, p, w, Or.inl hneg⟩
  · intro α p w
    by_contra hneg
    exact hall ⟨α, α, p, w, Or.inr (Or.inl hneg)⟩
  · intro α β p w
    by_contra hneg
    exact hall ⟨α, β, p, w, Or.inr (Or.inr hneg)⟩

private def frSubspaceKnows : Formula FRAgent FRProp → Set FRProp
  | .atom p => {w : FRProp | frSubspace w ≤ frSubspace p}
  | .neg (.atom p) => {w : FRProp | MutuallyExclusive (frSubspace w) (frSubspace p)}
  | .knows _ (.atom _) => Set.univ
  | .and φ ψ => frSubspaceKnows φ ∩ frSubspaceKnows ψ
  | _ => ∅

private lemma frSubspaceKnows_disjoint_neg (φ : Formula FRAgent FRProp) (w : FRProp) :
    ¬ (w ∈ frSubspaceKnows φ ∧ w ∈ frSubspaceKnows φ.neg) := by
  cases φ with
  | atom p =>
      rintro ⟨hle, hexcl⟩
      have hbot : frSubspace w ≤ ⊥ := by
        calc
          frSubspace w ≤ frSubspace p ⊓ (frSubspace p)ᗮ := le_inf hle hexcl
          _ = ⊥ := Submodule.inf_orthogonal_eq_bot (frSubspace p)
      exact frSubspace_ne_bot w (le_bot_iff.mp hbot)
  | neg _ | imp _ _ | and _ _ | or _ _ | box _ | dia _ | knows _ _ =>
      rintro ⟨_, hneg⟩
      exact hneg

/-- **Non-vacuity and sharpness witness 1 (EQ + ES + DIST + NCK, falsifying EC):** Constructs a
6-world `EpistemicModel` realizing `hardyState` together with **EQ**, **ES**, **DIST**, and
**NCK** (showing all hypotheses of both Theorem 1 and Corollary 1 are jointly satisfiable, and
that **EC** is essential in `frauchiger_renner_nogo`). -/
theorem exists_realizesFR_eq_es_dist_nck :
    ∃ M : EpistemicModel FRAgent FRProp FRProp,
      RealizesQuantumProtocol hardyState M ∧
        M.SatisfiesEQ ∧
        M.SatisfiesES ∧
        M.Validates (distSet FRAgent FRProp) ∧
        M.Validates (nckSet FRAgent FRProp) ∧
        ¬ M.SatisfiesEC := by
  let M : EpistemicModel FRAgent FRProp FRProp :=
    { rel := fun _ _ ↦ True
      val := fun p ↦ {p}
      knows := fun _ φ ↦ frSubspaceKnows φ }
  have hFR : RealizesQuantumProtocol hardyState M :=
    { realizes_pos_prob := fun p _ ↦ ⟨p, rfl⟩
      subspace_entails := fun _ _ _ _ hle hw ↦ le_trans hw hle
      exclusive_entails := fun _ _ _ _ hexcl hw ↦ le_trans hw hexcl
      cond_prob_one := fun _ _ _ _ _ _ _ ↦ trivial }
  have hEQ : M.SatisfiesEQ := fun _ p _ _ ↦
    ⟨p, trivial, show frSubspace p ≤ frSubspace p from le_rfl⟩
  have hES : M.SatisfiesES := fun _ p w hboth ↦
    frSubspaceKnows_disjoint_neg (.atom p) w hboth
  have hdist : M.Validates (distSet FRAgent FRProp) := by
    rintro _ ⟨α, φ, ψ, rfl⟩ w ⟨hφ, hψ⟩
    exact ⟨hφ, hψ⟩
  have hnck : M.Validates (nckSet FRAgent FRProp) := by
    rintro _ ⟨α, φ, rfl⟩ w hboth
    exact frSubspaceKnows_disjoint_neg φ w hboth
  refine ⟨M, hFR, hEQ, hES, hdist, hnck, ?_⟩
  intro hEC
  exact frauchiger_renner_nogo M hFR ⟨hEQ, hES, hEC⟩

/-- **Sharpness witness 2 (EQ + EC, falsifying ES):** Constructs a 2-world model realizing
`hardyState` together with **EQ** and **EC**, showing **ES** is essential in
`frauchiger_renner_nogo`. -/
theorem exists_realizesFR_eq_ec :
    ∃ M : EpistemicModel FRAgent FRProp (Fin 2),
      RealizesQuantumProtocol hardyState M ∧
        M.SatisfiesEQ ∧
        M.SatisfiesEC ∧
        ¬ M.SatisfiesES := by
  let M : EpistemicModel FRAgent FRProp (Fin 2) :=
    { rel := fun _ _ ↦ True
      val := fun _ ↦ {0}
      knows := fun _ _ ↦ Set.univ }
  have hFR : RealizesQuantumProtocol hardyState M :=
    { realizes_pos_prob := fun _ _ ↦ ⟨0, rfl⟩
      subspace_entails := fun _ _ _ _ _ _ ↦ trivial
      exclusive_entails := fun _ _ _ _ _ _ ↦ trivial
      cond_prob_one := fun _ _ _ _ _ _ _ ↦ trivial }
  have hEQ : M.SatisfiesEQ := fun _ _ _ _ ↦ ⟨0, trivial, trivial⟩
  have hEC : M.SatisfiesEC := fun _ _ _ _ ⟨_, hn⟩ ↦ hn trivial
  refine ⟨M, hFR, hEQ, hEC, ?_⟩
  intro hES
  exact frauchiger_renner_nogo M hFR ⟨hEQ, hES, hEC⟩

/-- **Sharpness witness 3 (ES + EC, falsifying EQ):** Constructs a 2-world model realizing
`hardyState` together with **ES** and **EC**, showing **EQ** is essential in
`frauchiger_renner_nogo`. -/
theorem exists_realizesFR_es_ec :
    ∃ M : EpistemicModel FRAgent FRProp (Fin 2),
      RealizesQuantumProtocol hardyState M ∧
        M.SatisfiesES ∧
        M.SatisfiesEC ∧
        ¬ M.SatisfiesEQ := by
  let M : EpistemicModel FRAgent FRProp (Fin 2) :=
    { rel := fun _ _ ↦ True
      val := fun _ ↦ {0}
      knows := fun _ _ ↦ ∅ }
  have hFR : RealizesQuantumProtocol hardyState M :=
    { realizes_pos_prob := fun _ _ ↦ ⟨0, rfl⟩
      subspace_entails := fun _ _ _ _ _ h ↦ False.elim h
      exclusive_entails := fun _ _ _ _ _ h ↦ False.elim h
      cond_prob_one := fun _ _ _ _ _ _ h ↦ False.elim h }
  have hES : M.SatisfiesES := fun _ _ _ ⟨h, _⟩ ↦ h
  have hEC : M.SatisfiesEC := fun _ _ _ _ ⟨h, _⟩ ↦ h
  refine ⟨M, hFR, hES, hEC, ?_⟩
  intro hEQ
  exact frauchiger_renner_nogo M hFR ⟨hEQ, hES, hEC⟩

end EpistemicModelsAndFR

end Papers.arxiv_2009_00321
