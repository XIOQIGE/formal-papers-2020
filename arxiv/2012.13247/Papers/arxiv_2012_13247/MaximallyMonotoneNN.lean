module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Pesquet, Audrey Repetti,
   Matthieu Terris, Yves Wiaux, "Learning Maximally Monotone Operators for Image Recovery",
   arXiv:2012.13247v2, https://arxiv.org/abs/2012.13247. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzUniversal
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.NumericalAnalysis.NeuralNetwork.Nonexpansive
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maximally Monotone Operators, Feedforward Networks, and Stationary MMOs

This module formalizes Sections 1, 2.1, 2.2, 2.3, and Appendix A of Jean-Christophe Pesquet,
Audrey Repetti, Matthieu Terris, and Yves Wiaux, *Learning Maximally Monotone Operators for Image
Recovery* (`arXiv:2012.13247v2`):

- **Minty characterization (Eq. (1.4))**: equivalence between maximal monotonicity of
  $A : \mathcal{H} \to 2^{\mathcal{H}}$ and Minty's graph-monotonicity maximality condition
  (`isMaximalMonotone_iff_forall_mem_iff`).
- **Resolvent-nonexpansive bijection (Proposition 2.1, Eqs. (2.1)–(2.2))**: bijection
  between maximally monotone operators $A$ on a real Hilbert space and $1$-Lipschitz operators $Q$
  via $J_A = \frac{\mathrm{Id} + Q}{2}$ and the repaired operator inversion formula
  $A = \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} - \mathrm{Id}$ (`opFromNonexpansive`,
  `proposition_2_1`), together with a compiling counterexample on $\mathbb{R}$ showing that the
  literal inversion formula $2(\mathrm{Id} + Q)^{-1} - \mathrm{Id}$ printed in Eq. (2.2) does
  not equal $A$ (`proposition_2_1_eq22_counterexample`).
- **Feedforward neural networks (Model 2.2, Proposition A.1)**: $M$-layer Hilbert-space
  feedforward networks (`FeedforwardNet`), weight-matrix product operators (`euclidWeightProd`),
  and sufficient nonexpansiveness criteria under averaged activations (`proposition_A_1_i`,
  `proposition_A_1_ii`, `proposition_A_1_iii`).
- **Stationary maximally monotone operators (Definition 2.5, Proposition 2.6)**: definition of
  stationary MMOs on Hilbert product spaces $\mathcal{H} = \mathcal{H}_1 \times \cdots \times
  \mathcal{H}_K$ (`IsStationaryMMO`), proof that every stationary MMO is maximally monotone
  (`IsStationaryMMO.isMaximalMonotone`), and sufficient condition for stationarity from
  $\mathrm{ran}(A + \mathrm{Id}) = \mathcal{H}$ and coordinatewise monotonicity
  (`isStationaryMMO_of_resolvent_range`).

## Main declarations

- `Papers.arxiv_2012_13247.isMaximalMonotone_iff_forall_mem_iff`
- `Papers.arxiv_2012_13247.opFromNonexpansive`,
  `Papers.arxiv_2012_13247.isMaximalMonotone_opFromNonexpansive`,
  `Papers.arxiv_2012_13247.resolvent_opFromNonexpansive`,
  `Papers.arxiv_2012_13247.proposition_2_1`,
  `Papers.arxiv_2012_13247.proposition_2_1_eq22_counterexample`
- `Papers.arxiv_2012_13247.FeedforwardNet`, `Papers.arxiv_2012_13247.FeedforwardNet.eval`,
  `Papers.arxiv_2012_13247.euclidWeightProd`,
  `Papers.arxiv_2012_13247.proposition_A_1_i`,
  `Papers.arxiv_2012_13247.proposition_A_1_ii`,
  `Papers.arxiv_2012_13247.proposition_A_1_iii`
- `Papers.arxiv_2012_13247.IsStationaryMMO`,
  `Papers.arxiv_2012_13247.IsStationaryMMO.isMaximalMonotone`,
  `Papers.arxiv_2012_13247.isStationaryMMO_iff_resolvent`,
  `Papers.arxiv_2012_13247.isStationaryMMO_of_resolvent_range`,
  `Papers.arxiv_2012_13247.piLpProdOp`,
  `Papers.arxiv_2012_13247.isMaximalMonotone_piLpProdOp`
- `Papers.arxiv_2012_13247.exists_nontrivial_feedforwardNet_nonexpansive`

## Source correspondence

- Eq. (1.4): `isMaximalMonotone_iff_forall_mem_iff`.
- Proposition 2.1 (Eqs. (2.1)–(2.2)): `opFromNonexpansive`, `proposition_2_1`,
  `proposition_2_1_eq22_counterexample`.
- Model 2.2 (Eqs. (2.3)–(2.4)): `FeedforwardNet`, `FeedforwardNet.eval`.
- Proposition A.1 (Eqs. (A.1)–(A.2)): `proposition_A_1_i` (item (i)),
  `proposition_A_1_ii` (item (ii), Eq. (A.1)),
  `proposition_A_1_iii` (item (iii), Eq. (A.2)).
- Definition 2.5 (Eqs. (2.5)–(2.7)): `IsStationaryMMO`, `isStationaryMMO_iff_resolvent`.
- Proposition 2.6 (Eq. (2.8)): `IsStationaryMMO.isMaximalMonotone` (item (i)),
  `isStationaryMMO_of_resolvent_range` (item (ii), Eq. (2.8)).

## Formalization notes

- In Proposition 2.1 (Eq. (2.2)), the paper writes
  $A = 2(\mathrm{Id} + Q)^{-1} - \mathrm{Id}$ as the inverse relation of
  $J_A = (\mathrm{Id} + Q)/2$. On $H = \mathbb{R}$ with $Q(x) = 1$,
  $J_A(x) = (x + 1)/2$ corresponds to $A(x) = \{x - 1\} =
  \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1}(x) - x$, whereas $2(\mathrm{Id} + Q)^{-1}(0) - 0 =
  \{-2\} \neq \{-1\} = A(0)$. Both `opFromNonexpansive` (the repaired formula) and
  `proposition_2_1_eq22_counterexample` (the disproof on $\mathbb{R}$) are formalized below.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2012_13247

/-! ### Minty Characterization and Resolvent-Nonexpansive Bijection -/

section MaximallyMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Minty's graph-monotonicity equivalence for maximal monotonicity: $A : H \to \mathcal{P}(H)$
is maximally monotone if and only if $u_1 \in A(x_1) \iff \forall x_2,\, \forall u_2 \in A(x_2),\,
\langle x_1 - x_2, u_1 - u_2 \rangle \ge 0$ for all $x_1, u_1 \in H$. -/
theorem isMaximalMonotone_iff_forall_mem_iff {A : H → Set H} :
    MonotoneOperator.IsMaximalMonotone A ↔
      ∀ x₁ u₁ : H, u₁ ∈ A x₁ ↔ ∀ x₂ : H, ∀ u₂ ∈ A x₂, 0 ≤ ⟪x₁ - x₂, u₁ - u₂⟫_ℝ := by
  rw [MonotoneOperator.isMaximalMonotone_iff, MonotoneOperator.isSetMonotone_iff]
  constructor
  · rintro ⟨hmono, hmax⟩ x₁ u₁
    exact ⟨fun hu₁ x₂ u₂ hu₂ ↦ hmono hu₁ hu₂, fun h ↦ hmax x₁ u₁ fun y v hv ↦ h y v hv⟩
  · intro h
    refine ⟨fun x₁ x₂ u₁ u₂ hu₁ hu₂ ↦ (h x₁ u₁).mp hu₁ x₂ u₂ hu₂,
      fun x₁ u₁ hrel ↦ (h x₁ u₁).mpr fun x₂ u₂ hu₂ ↦ hrel hu₂⟩

end MaximallyMonotone

section ResolventNonexpansiveBijection

/-- The set-valued operator $A = \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} - \mathrm{Id}$
associated with a map $Q : H \to H$, repairing the missing argument scaling in
$2(\mathrm{Id} + Q)^{-1} - \mathrm{Id}$. -/
noncomputable def opFromNonexpansive {H : Type*} [AddCommGroup H] [Module ℝ H] (Q : H → H) :
    H → Set H :=
  MonotoneOperator.opAdd
    (MonotoneOperator.opInv (MonotoneOperator.ofFun fun x ↦ (1 / 2 : ℝ) • (x + Q x)))
    (MonotoneOperator.ofFun (-id))

/-- Definitional unfolding of `opFromNonexpansive`. -/
theorem opFromNonexpansive_def {H : Type*} [AddCommGroup H] [Module ℝ H] (Q : H → H) :
    opFromNonexpansive Q =
      MonotoneOperator.opAdd
        (MonotoneOperator.opInv (MonotoneOperator.ofFun fun x ↦ (1 / 2 : ℝ) • (x + Q x)))
        (MonotoneOperator.ofFun (-id)) :=
  rfl

/-- Membership characterization for `opFromNonexpansive`. -/
@[simp, grind =]
theorem mem_opFromNonexpansive_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {Q : H → H} {x y : H} :
    y ∈ opFromNonexpansive Q x ↔ (1 / 2 : ℝ) • ((x + y) + Q (x + y)) = x := by
  simp only [opFromNonexpansive_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_opInv_iff,
    MonotoneOperator.mem_ofFun_iff, Pi.neg_apply, id_eq]
  constructor
  · rintro ⟨u, hu, _, rfl, rfl⟩
    rw [show u = x + (u + -x) by abel] at hu
    exact hu.symm
  · intro h
    exact ⟨x + y, h.symm, -x, rfl, by abel⟩

/-- Explicit value relation $y \in \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1}(x) - x \iff
y = x - Q(x + y)$ for `opFromNonexpansive`. -/
theorem mem_opFromNonexpansive_iff_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {Q : H → H} {x y : H} :
    y ∈ opFromNonexpansive Q x ↔ y = x - Q (x + y) := by
  rw [mem_opFromNonexpansive_iff]
  constructor
  · intro h
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • ((x + y) + Q (x + y))) = (2 : ℝ) • x := congrArg _ h
    rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, two_smul] at h2
    calc y = (x + y) - x := by abel
      _ = (x + x - Q (x + y)) - x := by rw [← h2]; abel
      _ = x - Q (x + y) := by abel
  · intro h
    have hsum : (x + y) + Q (x + y) = (2 : ℝ) • x := by
      calc (x + y) + Q (x + y)
          = (x + (x - Q (x + y))) + Q (x + y) := by rw [← h]
        _ = x + x := by abel
        _ = (2 : ℝ) • x := (two_smul ℝ x).symm
    rw [hsum, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- For any $1$-Lipschitz map $Q : H \to H$ on a real inner product space,
`opFromNonexpansive Q` is maximally monotone. -/
theorem isMaximalMonotone_opFromNonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Q : H → H} (hQ : LipschitzWith 1 Q) :
    MonotoneOperator.IsMaximalMonotone (opFromNonexpansive Q) := by
  let T : H → H := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
  have hT_firm : IsFirmlyNonexpansive T := by
    rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
    have h2T : (fun x ↦ (2 : ℝ) • T x - x) = Q := by
      funext x
      simp only [T, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        add_sub_cancel_left]
    rw [h2T]
    exact hQ
  simpa [opFromNonexpansive_def, T] using
    MonotoneOperator.isMaximalMonotone_opInv_ofFun_sub_id hT_firm

/-- On a real Hilbert space, for any $1$-Lipschitz map $Q : H \to H$, the unit resolvent of
`opFromNonexpansive Q` is $x \mapsto \frac{1}{2}(x + Q(x))$. -/
theorem resolvent_opFromNonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H → H} (hQ : LipschitzWith 1 Q) :
    MonotoneOperator.resolvent (opFromNonexpansive Q) 1 = fun x ↦ (1 / 2 : ℝ) • (x + Q x) := by
  funext x
  symm
  rw [(isMaximalMonotone_opFromNonexpansive hQ).eq_resolvent_iff_mem one_pos, inv_one, one_smul,
    mem_opFromNonexpansive_iff, add_sub_cancel]

/-- **Resolvent-nonexpansive bijection**: on a real Hilbert space $H$, an operator
$A : H \to \mathcal{P}(H)$ is maximally monotone if and only if there exists a $1$-Lipschitz
operator $Q : H \to H$ such that $J_A(x) = \bigl\{\frac{1}{2}(x + Q(x))\bigr\}$ for all
$x \in H$, equivalently $A = \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} - \mathrm{Id}$. -/
theorem proposition_2_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H → Set H) :
    MonotoneOperator.IsMaximalMonotone A ↔
      ∃ Q : H → H, LipschitzWith 1 Q ∧
        (∀ x : H, MonotoneOperator.setResolvent A 1 x = {(1 / 2 : ℝ) • (x + Q x)}) ∧
        A = opFromNonexpansive Q := by
  constructor
  · intro hA
    let Q : H → H := fun x ↦ (2 : ℝ) • MonotoneOperator.resolvent A 1 x - x
    have hQ_lip : LipschitzWith 1 Q :=
      isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
        (hA.isFirmlyNonexpansive_resolvent one_pos)
    have hJA : ∀ x : H, (1 / 2 : ℝ) • (x + Q x) = MonotoneOperator.resolvent A 1 x := fun x ↦ by
      simp only [Q]
      rw [show x + ((2 : ℝ) • MonotoneOperator.resolvent A 1 x - x) =
        (2 : ℝ) • MonotoneOperator.resolvent A 1 x by abel, smul_smul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    have hset : ∀ x : H, MonotoneOperator.setResolvent A 1 x = {(1 / 2 : ℝ) • (x + Q x)} :=
      fun x ↦ by rw [hA.setResolvent_eq_singleton_resolvent one_pos x, hJA x]
    have hA_eq : A = opFromNonexpansive Q := by
      have h1 := hA.eq_opInv_resolvent_sub_id
      have hres_fun : MonotoneOperator.resolvent A 1 = fun x ↦ (1 / 2 : ℝ) • (x + Q x) :=
        funext fun x ↦ (hJA x).symm
      rw [hres_fun] at h1
      exact h1
    exact ⟨Q, hQ_lip, hset, hA_eq⟩
  · rintro ⟨Q, hQ, -, rfl⟩
    exact isMaximalMonotone_opFromNonexpansive hQ

/-- Resolvent-map extraction from maximal monotonicity on a real Hilbert space: if $A$ is
maximally monotone, there exists a $1$-Lipschitz map $Q : H \to H$ with
$J_A = \frac{1}{2}(\mathrm{Id} + Q)$ and $A = \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} -
\mathrm{Id}$. -/
theorem IsMaximalMonotone.exists_nonexpansive_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) :
    ∃ Q : H → H, LipschitzWith 1 Q ∧
      MonotoneOperator.resolvent A 1 = (fun x ↦ (1 / 2 : ℝ) • (x + Q x)) ∧
      A = opFromNonexpansive Q := by
  obtain ⟨Q, hQ, _, rfl⟩ := (proposition_2_1 A).mp hA
  exact ⟨Q, hQ, resolvent_opFromNonexpansive hQ, rfl⟩

/-- The literal unscaled inversion expression $2(\mathrm{Id} + Q)^{-1} - \mathrm{Id}$ without
scaling the argument of $(\mathrm{Id} + Q)^{-1}$. -/
noncomputable def literalEq22Op {H : Type*} [AddCommGroup H] [Module ℝ H] (Q : H → H) :
    H → Set H :=
  MonotoneOperator.opAdd
    (MonotoneOperator.opSmul (2 : ℝ)
      (MonotoneOperator.opInv (MonotoneOperator.ofFun fun x ↦ x + Q x)))
    (MonotoneOperator.ofFun (-id))

/-- Alternative parenthesization $2\bigl((\mathrm{Id} + Q)^{-1} - \mathrm{Id}\bigr)$ of the
unscaled inversion expression. -/
noncomputable def altEq22Op {H : Type*} [AddCommGroup H] [Module ℝ H] (Q : H → H) :
    H → Set H :=
  MonotoneOperator.opSmul (2 : ℝ)
    (MonotoneOperator.opAdd
      (MonotoneOperator.opInv (MonotoneOperator.ofFun fun x ↦ x + Q x))
      (MonotoneOperator.ofFun (-id)))

/-- Counterexample on $H = \mathbb{R}$ showing that the literal unscaled expression
$2(\mathrm{Id} + Q)^{-1} - \mathrm{Id}$ (under either operator-precedence parenthesization) fails
to recover $A$ from $J_A = \frac{\mathrm{Id} + Q}{2}$ for the $1$-Lipschitz constant map
$Q(x) = 1$, whereas $\bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} - \mathrm{Id}$
(`opFromNonexpansive Q`) recovers $A$. -/
theorem proposition_2_1_eq22_counterexample :
    ∃ (A : ℝ → Set ℝ) (Q : ℝ → ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      LipschitzWith 1 Q ∧
      (∀ x : ℝ, MonotoneOperator.resolvent A 1 x = (1 / 2 : ℝ) • (x + Q x)) ∧
      A = opFromNonexpansive Q ∧
      A ≠ literalEq22Op Q ∧
      A ≠ altEq22Op Q := by
  let Q : ℝ → ℝ := fun _ ↦ 1
  have hQ : LipschitzWith 1 Q := LipschitzWith.const' 1
  let A : ℝ → Set ℝ := opFromNonexpansive Q
  refine ⟨A, Q, isMaximalMonotone_opFromNonexpansive hQ, hQ, fun x ↦ ?_, rfl, ?_, ?_⟩
  · rw [resolvent_opFromNonexpansive hQ]
  · intro hEq
    have hmemA : (-1 : ℝ) ∈ A 0 := by
      rw [mem_opFromNonexpansive_iff_eq]
      norm_num [Q]
    have hmemLit : (-1 : ℝ) ∈ literalEq22Op Q 0 := by
      rw [← hEq]
      exact hmemA
    simp only [literalEq22Op, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_opSmul_iff,
      MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, Pi.neg_apply, id_eq, neg_zero,
      smul_eq_mul, Q] at hmemLit
    rcases hmemLit with ⟨_, ⟨u, hu, rfl⟩, _, rfl, heq⟩
    linarith
  · intro hEq
    have hmemA : (-1 : ℝ) ∈ A 0 := by
      rw [mem_opFromNonexpansive_iff_eq]
      norm_num [Q]
    have hmemAlt : (-1 : ℝ) ∈ altEq22Op Q 0 := by
      rw [← hEq]
      exact hmemA
    simp only [altEq22Op, MonotoneOperator.mem_opSmul_iff, MonotoneOperator.mem_opAdd_iff,
      MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, Pi.neg_apply, id_eq, neg_zero,
      smul_eq_mul, Q] at hmemAlt
    rcases hmemAlt with ⟨_, ⟨u, hu, _, rfl, rfl⟩, heq⟩
    linarith

end ResolventNonexpansiveBijection

/-! ### Feedforward Neural Networks and Nonexpansiveness Criteria -/

section FeedforwardNetworks

/-- An $M$-layer feedforward neural network $Q = T_M \cdots T_1$ with both input and output in a
real inner product space $\mathcal{H}$, across intermediate real inner product spaces
$(\mathcal{H}_m)_{0 \le m \le M}$ with $\mathcal{H} \simeq \mathcal{H}_0$ and
$\mathcal{H}_M \simeq \mathcal{H}$. -/
@[ext]
structure FeedforwardNet.{u} (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℕ) where
  /-- Sequence of layer spaces $(\mathcal{H}_m)_{0 \le m \le M}$. -/
  spaces : Fin (M + 1) → Type u
  [instGroup : ∀ m, NormedAddCommGroup (spaces m)]
  [instInner : ∀ m, InnerProductSpace ℝ (spaces m)]
  /-- Isometric identification between the input space $\mathcal{H}$ and $\mathcal{H}_0$. -/
  inIso : H ≃ₗᵢ[ℝ] spaces 0
  /-- Isometric identification between $\mathcal{H}_M$ and the output space $\mathcal{H}$. -/
  outIso : spaces ⟨M, Nat.lt_succ_self M⟩ ≃ₗᵢ[ℝ] H
  /-- Underlying $M$-layer Hilbert-space neural network. -/
  net : NeuralNetwork.HilbertNN M spaces

attribute [scoped instance] FeedforwardNet.instGroup FeedforwardNet.instInner

namespace FeedforwardNet

/-- Evaluation map $Q : \mathcal{H} \to \mathcal{H}$ of an $M$-layer `FeedforwardNet`. -/
def eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
    (Q : FeedforwardNet H M) (x : H) : H :=
  Q.outIso (Q.net.eval (Q.inIso x))

/-- Definitional unfolding of `FeedforwardNet.eval`. -/
theorem eval_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
    (Q : FeedforwardNet H M) (x : H) :
    Q.eval x = Q.outIso (Q.net.eval (Q.inIso x)) :=
  rfl

@[simp, grind =]
theorem eval_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}
    (Q : FeedforwardNet H M) (x : H) :
    Q.eval x = Q.outIso (Q.net.eval (Q.inIso x)) :=
  rfl

/-- Construct a `FeedforwardNet` directly from a `NeuralNetwork.HilbertNN` whose layer spaces are
all $\mathcal{H}$. -/
def ofSameSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (M : ℕ)
    (net : NeuralNetwork.HilbertNN M (fun _ ↦ H)) : FeedforwardNet H M where
  spaces := fun _ ↦ H
  inIso := LinearIsometryEquiv.refl ℝ H
  outIso := LinearIsometryEquiv.refl ℝ H
  net := net

@[simp]
theorem ofSameSpace_inIso (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (M : ℕ)
    (net : NeuralNetwork.HilbertNN M (fun _ ↦ H)) :
    (ofSameSpace H M net).inIso = LinearIsometryEquiv.refl ℝ H :=
  rfl

@[simp]
theorem ofSameSpace_outIso (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (M : ℕ)
    (net : NeuralNetwork.HilbertNN M (fun _ ↦ H)) :
    (ofSameSpace H M net).outIso = LinearIsometryEquiv.refl ℝ H :=
  rfl

@[simp]
theorem ofSameSpace_net (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (M : ℕ)
    (net : NeuralNetwork.HilbertNN M (fun _ ↦ H)) :
    (ofSameSpace H M net).net = net :=
  rfl

/-- Evaluation of `FeedforwardNet.ofSameSpace H M net` agrees with `net.eval`. -/
theorem eval_ofSameSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (M : ℕ)
    (net : NeuralNetwork.HilbertNN M (fun _ ↦ H)) (x : H) :
    (ofSameSpace H M net).eval x = net.eval x :=
  rfl

end FeedforwardNet

/-- **Submultiplicative weight-norm nonexpansiveness criterion**: if every activation operator
$R_m$ in an $M$-layer feedforward network is $\alpha_m$-averaged ($\alpha_m \in [0, 1]$) and
$\prod_{m=1}^M \|W_m\| \le 1$, then $Q$ is $1$-Lipschitz. -/
theorem proposition_A_1_i {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : ℕ} (Q : FeedforwardNet H M)
    (hact : ∀ m : Fin M,
      ∃ α : ℝ, NeuralNetwork.IsNonexpansiveAveraged α (Q.net.layers m).activation)
    (hnorm : ∏ m : Fin M, ‖(Q.net.layers m).weight‖ ≤ 1) :
    LipschitzWith 1 Q.eval := by
  have hnet : LipschitzWith 1 Q.net.eval := Q.net.lipschitzWith_one_of_prod_opNorm_le hact hnorm
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [FeedforwardNet.eval_def, dist_eq_norm, NNReal.coe_one, one_mul,
    ← map_sub, LinearIsometryEquiv.norm_map] using hnet.dist_le_mul (Q.inIso x) (Q.inIso y)

/-- **Separable interior activation nonexpansiveness criterion**: for an $M$-layer feedforward
network ($M \ge 1$) whose activations $R_m$ are $\alpha_m$-averaged ($\alpha_m \in [0, 1]$) and
coordinatewise separable on interior layers under Euclidean identifications $e_m$, if
$\|W_M \Lambda_{M-1} \cdots \Lambda_1 W_1\| \le 1$ for every choice of extreme diagonal matrices
$\Lambda_m \in \mathcal{D}_{m, \{1 - 2\alpha_m, 1\}}$, then $Q$ is $1$-Lipschitz. -/
theorem proposition_A_1_ii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : ℕ} (hM : 1 ≤ M) {K : Fin (M - 1) → ℕ} (Q : FeedforwardNet H M)
    (e : (m : Fin (M - 1)) → Q.spaces ⟨m.1 + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (α : Fin M → ℝ)
    (hact : ∀ m : Fin M, NeuralNetwork.IsNonexpansiveAveraged (α m) (Q.net.layers m).activation)
    (hsep : ∀ m : Fin (M - 1),
      ∃ ρ : Fin (K m) → ℝ → ℝ,
        ∀ (z : EuclideanSpace ℝ (Fin (K m))) (k : Fin (K m)),
          (e m ((Q.net.layers ⟨m.1, by omega⟩).activation ((e m).symm z))).ofLp k =
            ρ k (z.ofLp k))
    (hbound : ∀ Λ : (m : Fin (M - 1)) → Fin (K m) → ℝ,
      (∀ (m : Fin (M - 1)) (k : Fin (K m)),
        Λ m k = 1 - 2 * α ⟨m.1, by omega⟩ ∨ Λ m k = 1) →
      ‖Q.net.diagWeightedCLM hM e Λ‖ ≤ 1) :
    LipschitzWith 1 Q.eval := by
  have hnet : LipschitzWith 1 Q.net.eval :=
    Q.net.lipschitzWith_one_of_separable_signDiag hM e α hact hsep hbound
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [FeedforwardNet.eval_def, dist_eq_norm, NNReal.coe_one, one_mul,
    ← map_sub, LinearIsometryEquiv.norm_map] using hnet.dist_le_mul (Q.inIso x) (Q.inIso y)

/-- Prefix weight-matrix product $W_m W_{m-1} \cdots W_1 : \mathbb{R}^{K_0} \to_L \mathbb{R}^{K_m}$
for $1 \le m \le M$. -/
noncomputable def euclidWeightProdUpTo {M : ℕ} {K : Fin (M + 1) → ℕ}
    (W : (m : Fin M) → Matrix (Fin (K m.succ)) (Fin (K m.castSucc)) ℝ) :
    (m : ℕ) → (hm1 : 1 ≤ m) → (hmM : m ≤ M) →
      EuclideanSpace ℝ (Fin (K 0)) →L[ℝ] EuclideanSpace ℝ (Fin (K ⟨m, Nat.lt_succ_of_le hmM⟩))
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, hmM => NeuralNetwork.matrixToEuclideanCLM (W ⟨0, hmM⟩)
  | m + 2, _, hmM =>
      (NeuralNetwork.matrixToEuclideanCLM (W ⟨m + 1, hmM⟩)).comp
        (euclidWeightProdUpTo W (m + 1) (by omega) (Nat.le_of_succ_le hmM))

/-- Full weight-matrix product $W_M W_{M-1} \cdots W_1 : \mathbb{R}^{K_0} \to_L \mathbb{R}^{K_M}$
for $1 \le M$. -/
noncomputable def euclidWeightProd {M : ℕ} (hM : 1 ≤ M) {K : Fin (M + 1) → ℕ}
    (W : (m : Fin M) → Matrix (Fin (K m.succ)) (Fin (K m.castSucc)) ℝ) :
    EuclideanSpace ℝ (Fin (K 0)) →L[ℝ] EuclideanSpace ℝ (Fin (K ⟨M, Nat.lt_succ_self M⟩)) :=
  euclidWeightProdUpTo W M hM le_rfl

private lemma diagWeightedCLMUpTo_ones_eq_euclidWeightProdUpTo {M : ℕ} {K : Fin (M + 1) → ℕ}
    (W : (m : Fin M) → Matrix (Fin (K m.succ)) (Fin (K m.castSucc)) ℝ)
    (b : (m : Fin M) → EuclideanSpace ℝ (Fin (K m.succ)))
    (R : (m : Fin M) → EuclideanSpace ℝ (Fin (K m.succ)) → EuclideanSpace ℝ (Fin (K m.succ)))
    (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    (⟨fun i ↦ ⟨NeuralNetwork.matrixToEuclideanCLM (W i), b i, R i⟩⟩ :
      NeuralNetwork.HilbertNN M (fun i ↦ EuclideanSpace ℝ (Fin (K i)))).diagWeightedCLMUpTo
        (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ _ ↦ 1) m hm1 hmM =
      euclidWeightProdUpTo W m hm1 hmM := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rfl
    · rw [NeuralNetwork.HilbertNN.diagWeightedCLMUpTo_add_two, euclidWeightProdUpTo,
        ih (by omega) (Nat.le_of_succ_le hmM)]
      ext x i
      simp [NeuralNetwork.euclidDiagCLM_one]

/-- **Nonnegative-weight matrix nonexpansiveness criterion**: for an $M$-layer Euclidean network
($M \ge 1$) with entrywise nonnegative weight matrices $W_m \ge 0$, $\alpha_m$-averaged
activations ($\alpha_m \in [0, 1]$, separable on interior layers), and
$\|W_M \cdots W_1\| \le 1$, the induced network is $1$-Lipschitz. -/
theorem proposition_A_1_iii {M : ℕ} (hM : 1 ≤ M) {K : Fin (M + 1) → ℕ}
    (W : (m : Fin M) → Matrix (Fin (K m.succ)) (Fin (K m.castSucc)) ℝ)
    (hW_nonneg : ∀ m i j, 0 ≤ W m i j)
    (b : (m : Fin M) → EuclideanSpace ℝ (Fin (K m.succ)))
    (R : (m : Fin M) → EuclideanSpace ℝ (Fin (K m.succ)) → EuclideanSpace ℝ (Fin (K m.succ)))
    (α : Fin M → ℝ)
    (hact : ∀ m : Fin M, NeuralNetwork.IsNonexpansiveAveraged (α m) (R m))
    (hsep : ∀ m : Fin (M - 1),
      ∃ ρ : Fin (K (⟨m.1, Nat.lt_of_lt_pred m.isLt⟩ : Fin M).succ) → ℝ → ℝ,
        ∀ z k, R ⟨m.1, Nat.lt_of_lt_pred m.isLt⟩ z k = ρ k (z k))
    (hprod : ‖euclidWeightProd hM W‖ ≤ 1) :
    LipschitzWith 1
      (⟨fun m ↦ ⟨NeuralNetwork.matrixToEuclideanCLM (W m), b m, R m⟩⟩ :
        NeuralNetwork.HilbertNN M (fun m ↦ EuclideanSpace ℝ (Fin (K m)))).eval := by
  have hdiag : ‖(⟨fun m ↦ ⟨NeuralNetwork.matrixToEuclideanCLM (W m), b m, R m⟩⟩ :
      NeuralNetwork.HilbertNN M (fun m ↦ EuclideanSpace ℝ (Fin (K m)))).diagWeightedCLM hM
        (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ _ ↦ 1)‖ ≤ 1 := by
    rw [NeuralNetwork.HilbertNN.diagWeightedCLM_def,
      diagWeightedCLMUpTo_ones_eq_euclidWeightProdUpTo W b R M hM le_rfl]
    exact hprod
  exact NeuralNetwork.HilbertNN.lipschitzWith_one_of_nonneg_weights
    hM W hW_nonneg b R α hact hsep hdiag

end FeedforwardNetworks

/-! ### Stationary Maximally Monotone Operators -/

section StationaryMMO

/-- Coordinatewise $L^2$-product operator $B(x) = B_1(x^{(1)}) \times \cdots \times B_K(x^{(K)})$
on a finite $L^2$-Hilbert product `PiLp 2 H`. -/
def piLpProdOp {K : ℕ} {H : Fin K → Type*} (B : (k : Fin K) → H k → Set (H k))
    (x : PiLp 2 H) : Set (PiLp 2 H) :=
  {u | ∀ k : Fin K, u k ∈ B k (x k)}

/-- Definitional unfolding of `piLpProdOp`. -/
theorem piLpProdOp_def {K : ℕ} {H : Fin K → Type*} (B : (k : Fin K) → H k → Set (H k))
    (x : PiLp 2 H) :
    piLpProdOp B x = {u | ∀ k : Fin K, u k ∈ B k (x k)} :=
  rfl

@[simp, grind =]
theorem mem_piLpProdOp_iff {K : ℕ} {H : Fin K → Type*} {B : (k : Fin K) → H k → Set (H k)}
    {x u : PiLp 2 H} :
    u ∈ piLpProdOp B x ↔ ∀ k : Fin K, u k ∈ B k (x k) :=
  Iff.rfl

/-- The coordinatewise $L^2$-product of maximally monotone operators on Hilbert spaces
$(\mathcal{H}_k)_{1 \le k \le K}$ is maximally monotone. -/
theorem isMaximalMonotone_piLpProdOp {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] {B : (k : Fin K) → H k → Set (H k)}
    (hB : ∀ k : Fin K, MonotoneOperator.IsMaximalMonotone (B k)) :
    MonotoneOperator.IsMaximalMonotone (piLpProdOp B) := by
  have hmono : MonotoneOperator.IsSetMonotone (piLpProdOp B) := fun x y u v hu hv ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun k _ ↦ (hB k).isSetMonotone (hu k) (hv k)
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  refine ⟨WithLp.toLp 2 (fun k ↦ MonotoneOperator.resolvent (B k) 1 (y k)), fun k ↦ ?_⟩
  simpa using (hB k).sub_resolvent_mem one_pos (y k)

/-- An operator $A : \mathcal{H} \to \mathcal{P}(\mathcal{H})$ on a finite $L^2$-Hilbert
product space $\mathcal{H} = \mathcal{H}_1 \times \cdots \times \mathcal{H}_K$ is a *stationary
maximally monotone operator* (`IsStationaryMMO`) if its resolvent $J_A = (\mathrm{Id} + A)^{-1}$
is a single-valued operator $J : \mathcal{H} \to \mathcal{H}$ such that, for each
$k \in \{1, \ldots, K\}$, there exist a bounded linear operator
$\Pi_k : \mathcal{H} \to_L \mathcal{H}_k$ and a self-adjoint nonnegative operator
$\Omega_k : \mathcal{H} \to_L \mathcal{H}$ satisfying
$\|\Pi_k(2 J_A(x) - x - 2 J_A(y) + y)\|^2 \le \langle x - y, \Omega_k(x - y) \rangle$ for all
$x, y \in \mathcal{H}$, together with $\sum_{k=1}^K \Pi_k^* \Pi_k = \mathrm{Id}$ and
$\bigl\|\sum_{k=1}^K \Omega_k\bigr\| \le 1$. -/
def IsStationaryMMO {K : ℕ} (H : Fin K → Type*)
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] (A : PiLp 2 H → Set (PiLp 2 H)) : Prop :=
  ∃ J : PiLp 2 H → PiLp 2 H,
    (∀ y : PiLp 2 H, MonotoneOperator.setResolvent A 1 y = {J y}) ∧
    ∃ (P : (k : Fin K) → PiLp 2 H →L[ℝ] H k)
      (Ω : (k : Fin K) → PiLp 2 H →L[ℝ] PiLp 2 H),
      (∀ k, IsSelfAdjoint (Ω k)) ∧
      (∀ k, ∀ x : PiLp 2 H, 0 ≤ ⟪x, Ω k x⟫_ℝ) ∧
      (∑ k : Fin K, (P k).adjoint.comp (P k) = ContinuousLinearMap.id ℝ (PiLp 2 H)) ∧
      (‖∑ k : Fin K, Ω k‖ ≤ 1) ∧
      (∀ k : Fin K, ∀ x y : PiLp 2 H,
        ‖P k ((2 : ℝ) • J x - x - (2 : ℝ) • J y + y)‖ ^ 2 ≤ ⟪x - y, Ω k (x - y)⟫_ℝ)

/-- Definitional unfolding of `IsStationaryMMO`. -/
theorem isStationaryMMO_def {K : ℕ} (H : Fin K → Type*)
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] (A : PiLp 2 H → Set (PiLp 2 H)) :
    IsStationaryMMO H A =
      (∃ J : PiLp 2 H → PiLp 2 H,
        (∀ y : PiLp 2 H, MonotoneOperator.setResolvent A 1 y = {J y}) ∧
        ∃ (P : (k : Fin K) → PiLp 2 H →L[ℝ] H k)
          (Ω : (k : Fin K) → PiLp 2 H →L[ℝ] PiLp 2 H),
          (∀ k, IsSelfAdjoint (Ω k)) ∧
          (∀ k, ∀ x : PiLp 2 H, 0 ≤ ⟪x, Ω k x⟫_ℝ) ∧
          (∑ k : Fin K, (P k).adjoint.comp (P k) = ContinuousLinearMap.id ℝ (PiLp 2 H)) ∧
          (‖∑ k : Fin K, Ω k‖ ≤ 1) ∧
          (∀ k : Fin K, ∀ x y : PiLp 2 H,
            ‖P k ((2 : ℝ) • J x - x - (2 : ℝ) • J y + y)‖ ^ 2 ≤ ⟪x - y, Ω k (x - y)⟫_ℝ)) :=
  rfl

/-- Every stationary maximally monotone operator on
$\mathcal{H} = \mathcal{H}_1 \times \cdots \times \mathcal{H}_K$ is maximally monotone. -/
theorem IsStationaryMMO.isMaximalMonotone {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] {A : PiLp 2 H → Set (PiLp 2 H)}
    (hA : IsStationaryMMO H A) :
    MonotoneOperator.IsMaximalMonotone A := by
  rcases hA with ⟨J, hset, P, Ω, -, -, hP, hΩ_norm, hineq⟩
  let Q : PiLp 2 H → PiLp 2 H := fun x ↦ (2 : ℝ) • J x - x
  have hQ_lip : LipschitzWith 1 Q := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hnorm_Q : ‖Q x - Q y‖ ^ 2 = ∑ k : Fin K, ‖P k (Q x - Q y)‖ ^ 2 := by
      calc ‖Q x - Q y‖ ^ 2
          = ⟪Q x - Q y, Q x - Q y⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Q x - Q y, (ContinuousLinearMap.id ℝ (PiLp 2 H)) (Q x - Q y)⟫_ℝ := rfl
        _ = ⟪Q x - Q y, (∑ k : Fin K, (P k).adjoint.comp (P k)) (Q x - Q y)⟫_ℝ := by rw [← hP]
        _ = ⟪Q x - Q y, ∑ k : Fin K, (P k).adjoint (P k (Q x - Q y))⟫_ℝ := by
            simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
        _ = ∑ k : Fin K, ⟪Q x - Q y, (P k).adjoint (P k (Q x - Q y))⟫_ℝ := inner_sum _ _ _
        _ = ∑ k : Fin K, ⟪P k (Q x - Q y), P k (Q x - Q y)⟫_ℝ :=
            Finset.sum_congr rfl fun k _ ↦ ContinuousLinearMap.adjoint_inner_right (P k) _ _
        _ = ∑ k : Fin K, ‖P k (Q x - Q y)‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ real_inner_self_eq_norm_sq _
    have hrew : ∀ k : Fin K, P k (Q x - Q y) =
        P k ((2 : ℝ) • J x - x - (2 : ℝ) • J y + y) := fun k ↦ by
      congr 1
      dsimp only [Q]
      abel
    calc ‖Q x - Q y‖ ^ 2
        = ∑ k : Fin K, ‖P k ((2 : ℝ) • J x - x - (2 : ℝ) • J y + y)‖ ^ 2 := by
          simp_rw [hnorm_Q, hrew]
      _ ≤ ∑ k : Fin K, ⟪x - y, Ω k (x - y)⟫_ℝ := Finset.sum_le_sum fun k _ ↦ hineq k x y
      _ = ⟪x - y, (∑ k : Fin K, Ω k) (x - y)⟫_ℝ := by
          rw [← inner_sum]
          simp only [FunLike.coe_sum, Finset.sum_apply]
      _ ≤ ‖x - y‖ * ‖(∑ k : Fin K, Ω k) (x - y)‖ := real_inner_le_norm _ _
      _ ≤ ‖x - y‖ * (‖∑ k : Fin K, Ω k‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ((∑ k : Fin K, Ω k).le_opNorm (x - y)) (norm_nonneg _)
      _ ≤ ‖x - y‖ * (1 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hΩ_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖x - y‖ ^ 2 := by ring
  have hJ_eq : (fun z : PiLp 2 H ↦ (1 / 2 : ℝ) • (z + Q z)) = J := by
    funext z
    simp only [Q]
    rw [show z + ((2 : ℝ) • J z - z) = (2 : ℝ) • J z by abel, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hA_eq : A = opFromNonexpansive Q := by
    funext x
    ext u
    have hmemA : u ∈ A x ↔ x ∈ MonotoneOperator.setResolvent A 1 (x + u) := by
      rw [MonotoneOperator.mem_setResolvent_iff]
      simp only [one_smul]
      exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨u₁, hu₁, heq⟩ ↦ (add_left_cancel heq) ▸ hu₁⟩
    rw [hmemA, hset (x + u), Set.mem_singleton_iff, mem_opFromNonexpansive_iff, ← hJ_eq, eq_comm]
  rw [hA_eq]
  exact isMaximalMonotone_opFromNonexpansive hQ_lip

/-- Characterization of `IsStationaryMMO` in terms of `MonotoneOperator.IsMaximalMonotone` and
the canonical resolvent `MonotoneOperator.resolvent A 1`. -/
theorem isStationaryMMO_iff_resolvent {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] {A : PiLp 2 H → Set (PiLp 2 H)} :
    IsStationaryMMO H A ↔
      MonotoneOperator.IsMaximalMonotone A ∧
      ∃ (P : (k : Fin K) → PiLp 2 H →L[ℝ] H k)
        (Ω : (k : Fin K) → PiLp 2 H →L[ℝ] PiLp 2 H),
        (∀ k, IsSelfAdjoint (Ω k)) ∧
        (∀ k, ∀ x : PiLp 2 H, 0 ≤ ⟪x, Ω k x⟫_ℝ) ∧
        (∑ k : Fin K, (P k).adjoint.comp (P k) = ContinuousLinearMap.id ℝ (PiLp 2 H)) ∧
        (‖∑ k : Fin K, Ω k‖ ≤ 1) ∧
        (∀ k : Fin K, ∀ x y : PiLp 2 H,
          ‖P k ((2 : ℝ) • MonotoneOperator.resolvent A 1 x - x -
            (2 : ℝ) • MonotoneOperator.resolvent A 1 y + y)‖ ^ 2 ≤ ⟪x - y, Ω k (x - y)⟫_ℝ) := by
  constructor
  · intro hstat
    have hmax := hstat.isMaximalMonotone
    rcases hstat with ⟨J, hset, P, Ω, h1, h2, h3, h4, h5⟩
    have hJ : J = MonotoneOperator.resolvent A 1 := by
      funext y
      have hy := hset y
      rw [hmax.setResolvent_eq_singleton_resolvent one_pos y, Set.singleton_eq_singleton_iff] at hy
      exact hy.symm
    subst hJ
    exact ⟨hmax, P, Ω, h1, h2, h3, h4, h5⟩
  · rintro ⟨hmax, P, Ω, h1, h2, h3, h4, h5⟩
    exact ⟨MonotoneOperator.resolvent A 1,
      fun y ↦ hmax.setResolvent_eq_singleton_resolvent one_pos y, P, Ω, h1, h2, h3, h4, h5⟩

/-- Sufficient condition for stationarity: if $(\Pi_k)_{1 \le k \le K}$ satisfies
$\sum_{k=1}^K \Pi_k^* \Pi_k = \mathrm{Id}$, $\mathrm{ran}(A + \mathrm{Id}) = \mathcal{H}$, and
$\langle \Pi_k(p - q), \Pi_k(p' - q') \rangle \ge 0$ for all $(p, p'), (q, q') \in
\mathrm{gra}(A)$ and every $k \in \{1, \ldots, K\}$, then $A$ is a stationary MMO. -/
theorem isStationaryMMO_of_resolvent_range {K : ℕ} {H : Fin K → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] {A : PiLp 2 H → Set (PiLp 2 H)}
    (P : (k : Fin K) → PiLp 2 H →L[ℝ] H k)
    (hP : ∑ k : Fin K, (P k).adjoint.comp (P k) = ContinuousLinearMap.id ℝ (PiLp 2 H))
    (hsurj : ∀ y : PiLp 2 H, ∃ x : PiLp 2 H, y - x ∈ A x)
    (hmonk : ∀ k : Fin K, ∀ p q p' q' : PiLp 2 H,
      p' ∈ A p → q' ∈ A q → 0 ≤ ⟪P k (p - q), P k (p' - q')⟫_ℝ) :
    IsStationaryMMO H A := by
  have hmono : MonotoneOperator.IsSetMonotone A := fun p q p' q' hp' hq' ↦ by
    calc 0 ≤ ∑ k : Fin K, ⟪P k (p - q), P k (p' - q')⟫_ℝ :=
          Finset.sum_nonneg fun k _ ↦ hmonk k p q p' q' hp' hq'
      _ = ∑ k : Fin K, ⟪p - q, (P k).adjoint (P k (p' - q'))⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ (ContinuousLinearMap.adjoint_inner_right (P k) _ _).symm
      _ = ⟪p - q, ∑ k : Fin K, (P k).adjoint (P k (p' - q'))⟫_ℝ := (inner_sum _ _ _).symm
      _ = ⟪p - q, (∑ k : Fin K, (P k).adjoint.comp (P k)) (p' - q')⟫_ℝ := by
          simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
      _ = ⟪p - q, p' - q'⟫_ℝ := by rw [hP]; rfl
  have hmax : MonotoneOperator.IsMaximalMonotone A :=
    hmono.isMaximalMonotone_of_surjective_id_add hsurj
  rw [isStationaryMMO_iff_resolvent]
  refine ⟨hmax, P, fun k ↦ (P k).adjoint.comp (P k), ?_, ?_, hP, ?_, ?_⟩
  · intro k
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(P k).adjoint (P k x), y⟫_ℝ = ⟪x, (P k).adjoint (P k y)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · intro k x
    change 0 ≤ ⟪x, (P k).adjoint (P k x)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · rw [hP]
    exact ContinuousLinearMap.norm_id_le
  · intro k x y
    let p : PiLp 2 H := MonotoneOperator.resolvent A 1 x
    let q : PiLp 2 H := MonotoneOperator.resolvent A 1 y
    have hp : x - p ∈ A p := by simpa using hmax.sub_resolvent_mem one_pos x
    have hq : y - q ∈ A q := by simpa using hmax.sub_resolvent_mem one_pos y
    have hinner : 0 ≤ ⟪P k (p - q), P k (x - y) - P k (p - q)⟫_ℝ := by
      have hrew : P k (x - y) - P k (p - q) = P k ((x - p) - (y - q)) := by
        calc P k (x - y) - P k (p - q)
            = P k ((x - y) - (p - q)) := (map_sub _ _ _).symm
          _ = P k ((x - p) - (y - q)) := by congr 1; abel
      rw [hrew]
      exact hmonk k p q (x - p) (y - q) hp hq
    have hvec : P k ((2 : ℝ) • p - x - (2 : ℝ) • q + y) =
        (2 : ℝ) • P k (p - q) - P k (x - y) := by
      calc P k ((2 : ℝ) • p - x - (2 : ℝ) • q + y)
          = P k ((2 : ℝ) • (p - q) - (x - y)) := by congr 1; rw [smul_sub]; abel
        _ = (2 : ℝ) • P k (p - q) - P k (x - y) := by rw [map_sub, map_smul]
    have hsq : ‖(2 : ℝ) • P k (p - q) - P k (x - y)‖ ^ 2 =
        ‖P k (x - y)‖ ^ 2 - 4 * ⟪P k (p - q), P k (x - y) - P k (p - q)⟫_ℝ := by
      set a := P k (x - y)
      set b := P k (p - q)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
        inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm a b]
      ring
    have hrhs : ⟪x - y, ((P k).adjoint.comp (P k)) (x - y)⟫_ℝ = ‖P k (x - y)‖ ^ 2 := by
      change ⟪x - y, (P k).adjoint (P k (x - y))⟫_ℝ = ‖P k (x - y)‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rw [hvec, hsq, hrhs]
    linarith

end StationaryMMO

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Concrete $2$-dimensional non-vacuity witness: a $2$-layer feedforward neural network on
$\mathbb{R}^2$ with nontrivial coupling weights and `groupSort2` activation satisfies
`proposition_A_1_i`, is $1$-Lipschitz, and induces a maximally monotone operator via
`opFromNonexpansive`. -/
theorem exists_nontrivial_feedforwardNet_nonexpansive :
    ∃ Q : FeedforwardNet (EuclideanSpace ℝ (Fin 2)) 2,
      Q.eval ≠ 0 ∧ LipschitzWith 1 Q.eval ∧
        MonotoneOperator.IsMaximalMonotone (opFromNonexpansive Q.eval) := by
  let W₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
  let W₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
  let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let net : NeuralNetwork.HilbertNN 2 (fun _ ↦ EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun m ↦ match m with
      | ⟨0, _⟩ => { weight := W₁, bias := b₁, activation := NeuralNetwork.groupSort2 1 }
      | ⟨1, _⟩ => { weight := W₂, bias := 0, activation := id }⟩
  let Q := FeedforwardNet.ofSameSpace (EuclideanSpace ℝ (Fin 2)) 2 net
  have hact : ∀ m : Fin 2,
      ∃ α : ℝ, NeuralNetwork.IsNonexpansiveAveraged α (Q.net.layers m).activation := by
    intro m
    fin_cases m
    · exact ⟨1, NeuralNetwork.isNonexpansiveAveraged_one_of_lipschitzWith
        (NeuralNetwork.lipschitzWith_one_groupSort2 1)⟩
    · exact ⟨0, NeuralNetwork.isNonexpansiveAveraged_id ⟨le_rfl, zero_le_one⟩⟩
  have hnorm : ∏ m : Fin 2, ‖(Q.net.layers m).weight‖ ≤ 1 := by
    rw [Fin.prod_univ_two]
    have hW1 : ‖W₁‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound W₁ zero_le_one fun x ↦ ?_
      simp only [W₁, FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
      linarith [norm_nonneg x]
    have hW2 : ‖W₂‖ ≤ 1 := hW1
    calc ‖W₁‖ * ‖W₂‖ ≤ 1 * 1 := mul_le_mul hW1 hW2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hQ_lip : LipschitzWith 1 Q.eval := proposition_A_1_i Q hact hnorm
  refine ⟨Q, fun hzero ↦ ?_, hQ_lip, isMaximalMonotone_opFromNonexpansive hQ_lip⟩
  have h0 : (Q.eval 0) 0 = 0 := by rw [hzero]; rfl
  have hsort : NeuralNetwork.groupSort2 1 b₁ = b₁ := by
    ext i
    fin_cases i
    · have he := NeuralNetwork.groupSort2_even 1 b₁ 0
      simpa [b₁] using he
    · have ho := NeuralNetwork.groupSort2_odd 1 b₁ 0
      simpa [b₁] using ho
  have hval : (Q.eval 0) 0 = (1 / 2 : ℝ) := by
    change (W₂ (NeuralNetwork.groupSort2 1 (W₁ 0 + b₁)) + 0) 0 = 1 / 2
    rw [map_zero, zero_add, hsort, add_zero]
    simp [W₂, b₁]
  linarith

end Witnesses

end Papers.arxiv_2012_13247
