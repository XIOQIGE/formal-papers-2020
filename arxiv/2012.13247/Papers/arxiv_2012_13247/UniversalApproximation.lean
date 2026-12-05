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

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzUniversal
public import Papers.arxiv_2012_13247.MaximallyMonotoneNN
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Universal Approximation of Stationary Maximally Monotone Operators

This module formalizes Section 2.4 of Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris,
and Yves Wiaux, *Learning Maximally Monotone Operators for Image Recovery* (`arXiv:2012.13247v2`),
establishing universal approximation of stationary maximally monotone operators (MMOs) on
$\mathbb{R}^K$ and their convex combinations by nonexpansive feedforward neural networks under
standard Lean axioms:

- **Function lattices and Lipschitz Stone–Weierstrass (`Definition 2.12`, `Proposition 2.13`)**:
  closure of scalar nonexpansive network classes under pointwise $\min$ and $\max$
  (`isFunctionLattice_inScalarNNClass`) and uniform density of two-point-interpolating
  $1$-Lipschitz function lattices on compact metric spaces (`proposition_2_13`).
- **Scalar universal approximation on normed spaces and subspaces (`Corollary 2.14`,
  `Remark 2.15`)**: uniform approximation on compact sets of $1$-Lipschitz scalar functions on
  arbitrary real normed spaces (`corollary_2_14`, `remark_2_15`, `remark_2_15_submodule`) and
  Euclidean subspaces (`corollary_2_14_submodule`) by $\mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$
  under any norm.
- **Universal approximation of stationary MMOs (`Theorem 2.16`)**: uniform approximation on compact
  subsets $S \subseteq \mathbb{R}^K$ of the resolvent $J_A$ (`theorem_2_16_i`) and graph
  approximation (`theorem_2_16_ii`) of any stationary MMO $A$ by
  $A_\varepsilon = \bigl(\frac{\mathrm{Id} + Q_\varepsilon}{2}\bigr)^{-1} - \mathrm{Id}$ for a
  nonexpansive network $Q_\varepsilon \in \mathcal{N}_{\mathcal{F}}(\mathbb{R}^K, \mathbb{R}^K)$
  (`theorem_2_16`).
- **Convex combinations of stationary MMOs (`Corollary 2.17`) and sharpness (`Remark 2.18`)**:
  firm nonexpansiveness of convex combinations $\sum_{i=1}^I \omega_i J_{A_i}$
  (`isFirmlyNonexpansive_convexComb_resolvent`), universal approximation of the induced MMO
  (`corollary_2_17`, `corollary_2_17_of_resolvent_eq`), necessity of firm nonexpansiveness
  (`remark_2_18`, `not_approx_nonexpansive_of_expansive`), and a $2$-dimensional non-diagonal
  orthogonal-conjugate stationary MMO witness (`exists_nontrivial_theorem_2_16_witness`).

## Main declarations

- `Papers.arxiv_2012_13247.isFunctionLattice_inScalarNNClass`
- `Papers.arxiv_2012_13247.proposition_2_13`
- `Papers.arxiv_2012_13247.corollary_2_14`,
  `Papers.arxiv_2012_13247.corollary_2_14_submodule`,
  `Papers.arxiv_2012_13247.remark_2_15`,
  `Papers.arxiv_2012_13247.remark_2_15_submodule`
- `Papers.arxiv_2012_13247.graph_approx_of_resolvent_approx`,
  `Papers.arxiv_2012_13247.theorem_2_16`,
  `Papers.arxiv_2012_13247.theorem_2_16_i`,
  `Papers.arxiv_2012_13247.theorem_2_16_ii`
- `Papers.arxiv_2012_13247.isFirmlyNonexpansive_convexComb_resolvent`,
  `Papers.arxiv_2012_13247.corollary_2_17`,
  `Papers.arxiv_2012_13247.corollary_2_17_of_resolvent_eq`
- `Papers.arxiv_2012_13247.remark_2_18`,
  `Papers.arxiv_2012_13247.exists_nontrivial_theorem_2_16_witness`,
  `Papers.arxiv_2012_13247.not_approx_nonexpansive_of_expansive`,
  `Papers.arxiv_2012_13247.not_approx_nonexpansive_of_expansive_scalar`

## Source correspondence

- Definition 2.12: `NeuralNetwork.IsFunctionLattice`, `isFunctionLattice_inScalarNNClass`.
- Proposition 2.13: `proposition_2_13`.
- Corollary 2.14 (Eq. (2.16)): `corollary_2_14`, `corollary_2_14_submodule`.
- Remark 2.15: `remark_2_15`, `remark_2_15_submodule`.
- Theorem 2.16: `theorem_2_16`, `theorem_2_16_i` (item (i)), `theorem_2_16_ii` (item (ii)).
- Corollary 2.17: `isFirmlyNonexpansive_convexComb_resolvent`, `corollary_2_17`,
  `corollary_2_17_of_resolvent_eq`.
- Remark 2.18: `remark_2_18`, `not_approx_nonexpansive_of_expansive`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2012_13247

/-! ### Lipschitz Lattice Stone–Weierstrass and Scalar Universal Approximation -/

section LatticeAndScalarApproximation

/-- For any allowable activation dictionary $\mathcal{F}$ and real normed space $V$, the class of
realizations of scalar nonexpansive networks $\mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$ forms a
function lattice closed under pointwise minimum and maximum. -/
theorem isFunctionLattice_inScalarNNClass {F : NeuralNetwork.ActivationDict}
    (hF : NeuralNetwork.IsAllowableActivationDict F)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NeuralNetwork.IsFunctionLattice
      {g : V → ℝ | ∃ Q : NeuralNetwork.EuclidNN V 1,
        NeuralNetwork.InScalarNNClass F V Q ∧ ∀ x : V, g x = Q.evalScalar x} := by
  refine ⟨?_, ?_⟩
  · rintro g₁ ⟨Q₁, hQ₁, hg₁⟩ g₂ ⟨Q₂, hQ₂, hg₂⟩
    obtain ⟨Q, hQ, hmin⟩ := hQ₁.min hF hQ₂
    exact ⟨Q, hQ, fun x ↦ by simp [hg₁ x, hg₂ x, hmin x]⟩
  · rintro g₁ ⟨Q₁, hQ₁, hg₁⟩ g₂ ⟨Q₂, hQ₂, hg₂⟩
    obtain ⟨Q, hQ, hmax⟩ := hQ₁.max hF hQ₂
    exact ⟨Q, hQ, fun x ↦ by simp [hg₁ x, hg₂ x, hmax x]⟩

/-- **Lipschitz lattice Stone–Weierstrass theorem**: on any compact metric space $(E, d)$ with at
least two distinct points, any sub-lattice $\mathcal{L}_E \subseteq \mathrm{Lip}_1(E, \mathbb{R})$
satisfying the two-point interpolation property is uniformly dense in
$\mathrm{Lip}_1(E, \mathbb{R})$. -/
theorem proposition_2_13 {E : Type*} [MetricSpace E] [CompactSpace E]
    (h2 : ∃ u v : E, u ≠ v) (L : Set (E → ℝ))
    (hLip : ∀ h ∈ L, LipschitzWith 1 h)
    (hLat : NeuralNetwork.IsFunctionLattice L)
    (hinterp : ∀ u v : E, u ≠ v → ∀ ζ η : ℝ, |ζ - η| ≤ dist u v →
      ∃ h ∈ L, h u = ζ ∧ h v = η)
    {f : E → ℝ} (hf : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ L, ∀ x : E, |g x - f x| < ε :=
  NeuralNetwork.dense_of_isFunctionLattice_of_twoPoint h2 L hLip hLat hinterp hf hε

/-- **Scalar universal approximation on real normed spaces**: for any real normed space $V$ (under
any norm), any $1$-Lipschitz function $h : V \to \mathbb{R}$, any compact subset $E \subseteq V$,
any $\varepsilon > 0$, and any allowable activation dictionary $\mathcal{F}$, there exists a
nonexpansive network $Q \in \mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$ such that
$|h(x) - Q(x)| \le \varepsilon$ for all $x \in E$. -/
theorem corollary_2_14 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} (hh : LipschitzWith 1 h) {E : Set V} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q : NeuralNetwork.EuclidNN V 1,
      NeuralNetwork.InScalarNNClass F V Q ∧ ∀ x ∈ E, |h x - Q.evalScalar x| ≤ ε :=
  NeuralNetwork.exists_inScalarNNClass_approx_compact hh hE hε hF

/-- **Scalar universal approximation on Euclidean subspaces**: for any linear subspace
$V \subseteq \mathbb{R}^K$, any $1$-Lipschitz function $h : V \to \mathbb{R}$, any compact subset
$E \subseteq V$, any $\varepsilon > 0$, and any allowable activation dictionary $\mathcal{F}$,
there exists $Q \in \mathcal{N}_{\mathcal{F}}(V, \mathbb{R})$ satisfying
$|h(x) - Q(x)| \le \varepsilon$ for all $x \in E$. -/
theorem corollary_2_14_submodule {K : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin K)))
    {h : V → ℝ} (hh : LipschitzWith 1 h) {E : Set V} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q : NeuralNetwork.EuclidNN V 1,
      NeuralNetwork.InScalarNNClass F V Q ∧ ∀ x ∈ E, |h x - Q.evalScalar x| ≤ ε :=
  NeuralNetwork.exists_inScalarNNClass_approx_compact hh hE hε hF

/-- **Norm-independence of scalar universal approximation**: the uniform approximation of
$1$-Lipschitz scalar functions on compact subsets holds regardless of the chosen norm on $V$. -/
theorem remark_2_15 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} (hh : LipschitzWith 1 h) {E : Set V} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q : NeuralNetwork.EuclidNN V 1,
      NeuralNetwork.InScalarNNClass F V Q ∧ ∀ x ∈ E, |h x - Q.evalScalar x| ≤ ε :=
  corollary_2_14 hh hE hε hF

/-- **Norm-independence on subspaces of $\mathbb{R}^K$**: for any linear subspace
$V \subseteq \mathbb{R}^K$ and any normed-space norm on $V$ (represented via a real normed space
$W$ linearly isomorphic to $V$ via $e : W \simeq_{\mathrm{lin}} V$), every scalar function
$h : V \to \mathbb{R}$ that is $1$-Lipschitz under the $W$-norm is uniformly approximable on
$W$-compact subsets $E \subseteq V$ by $\mathcal{N}_{\mathcal{F}}(W, \mathbb{R}) \circ e^{-1}$.
-/
theorem remark_2_15_submodule {K : ℕ} {V : Submodule ℝ (Fin K → ℝ)}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : W ≃ₗ[ℝ] V)
    {h : V → ℝ} (hh : LipschitzWith 1 (fun w : W ↦ h (e w)))
    {E : Set V} (hE : IsCompact (e.symm '' E)) {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q : NeuralNetwork.EuclidNN W 1,
      NeuralNetwork.InScalarNNClass F W Q ∧ ∀ x ∈ E, |h x - Q.evalScalar (e.symm x)| ≤ ε := by
  obtain ⟨Q, hQ, hbound⟩ := corollary_2_14 hh hE hε hF
  refine ⟨Q, hQ, fun x hx ↦ ?_⟩
  simpa only [LinearEquiv.apply_symm_apply] using
    hbound (e.symm x) (Set.mem_image_of_mem e.symm hx)

/-- Canonical realization of any Euclidean feedforward network
`Q : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K` as an $M$-layer `FeedforwardNet`
on $\mathbb{R}^K$ (`M = Q.mid.toHilbertRepr.numLayers + 1`). -/
noncomputable def FeedforwardNet.ofEuclidNN {K : ℕ}
    (Q : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K) :
    FeedforwardNet (EuclideanSpace ℝ (Fin K))
      (Q.mid.toHilbertRepr.{0}.numLayers + 1) where
  spaces := NeuralNetwork.prependSpace (EuclideanSpace ℝ (Fin K)) Q.mid.toHilbertRepr.{0}.spaces
  inIso := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin K))
  outIso := Q.mid.toHilbertRepr.{0}.outIso
  net := Q.toHilbertNN

/-- Evaluating `FeedforwardNet.ofEuclidNN Q` agrees pointwise with `Q.eval`. -/
theorem FeedforwardNet.eval_ofEuclidNN {K : ℕ}
    (Q : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K)
    (x : EuclideanSpace ℝ (Fin K)) :
    (FeedforwardNet.ofEuclidNN Q).eval x = Q.eval x := by
  rw [FeedforwardNet.eval_def]
  exact Q.eval_toHilbertNN.{0} x

end LatticeAndScalarApproximation

/-! ### Graph Approximation Bridge and Operator-Induced Norm Helper -/

section Helpers

/-- **Graph approximation from resolvent approximation**: if $A$ is maximally monotone,
$Q_\varepsilon$ is $1$-Lipschitz, and $\|J_A(z) - J_{A_\varepsilon}(z)\| \le \varepsilon$ on $S$
for $A_\varepsilon = \bigl(\frac{\mathrm{Id} + Q_\varepsilon}{2}\bigr)^{-1} - \mathrm{Id}$, then
every $(x, y) \in \mathrm{gra}(A)$ with $x + y \in S$ admits $(x_\varepsilon, y_\varepsilon) \in
\mathrm{gra}(A_\varepsilon)$ within $\varepsilon$ of $(x, y)$. -/
theorem graph_approx_of_resolvent_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {Q_eps : H → H} (hQ : LipschitzWith 1 Q_eps)
    {S : Set H} {ε : ℝ}
    (hres : ∀ z ∈ S,
      ‖MonotoneOperator.resolvent A 1 z -
        MonotoneOperator.resolvent (opFromNonexpansive Q_eps) 1 z‖ ≤ ε) :
    ∀ x y : H, y ∈ A x → x + y ∈ S →
      ∃ x_eps y_eps : H,
        y_eps ∈ opFromNonexpansive Q_eps x_eps ∧ ‖x - x_eps‖ ≤ ε ∧ ‖y - y_eps‖ ≤ ε := by
  intro x y hy hxy
  let A_eps := opFromNonexpansive Q_eps
  let x_eps := MonotoneOperator.resolvent A_eps 1 (x + y)
  let y_eps := x - x_eps + y
  have hx_res : MonotoneOperator.resolvent A 1 (x + y) = x :=
    ((hA.eq_resolvent_iff one_pos).mpr ⟨y, hy, by simp⟩).symm
  have hx_bound : ‖x - x_eps‖ ≤ ε := by
    have hz := hres (x + y) hxy
    rwa [hx_res] at hz
  have hy_mem : y_eps ∈ A_eps x_eps := by
    have hsub := (isMaximalMonotone_opFromNonexpansive hQ).sub_resolvent_mem one_pos (x + y)
    have hrew : (1 : ℝ)⁻¹ • ((x + y) - x_eps) = y_eps := by
      rw [inv_one, one_smul]
      simp only [y_eps]
      abel
    rwa [hrew] at hsub
  have hy_bound : ‖y - y_eps‖ ≤ ε := by
    have hdiff : y - y_eps = -(x - x_eps) := by
      simp only [y_eps]
      abel
    rw [hdiff, norm_neg]
    exact hx_bound
  exact ⟨x_eps, y_eps, hy_mem, hx_bound, hy_bound⟩

private lemma inner_symmetric_nonneg_cauchy_schwarz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) (u v : H) :
    |⟪u, T v⟫_ℝ| ^ 2 ≤ ⟪u, T u⟫_ℝ * ⟪v, T v⟫_ℝ := by
  set a := ⟪u, T u⟫_ℝ
  set b := ⟪u, T v⟫_ℝ
  set c := ⟪v, T v⟫_ℝ
  have ha : 0 ≤ a := hT_nn u
  have hc : 0 ≤ c := hT_nn v
  have hsym : ⟪v, T u⟫_ℝ = b := by
    rw [real_inner_comm, hT_symm u v]
  have hquad : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c := fun t ↦ by
    have hnn := hT_nn (u - t • v)
    have hexp : ⟪u - t • v, T (u - t • v)⟫_ℝ = a - 2 * t * b + t ^ 2 * c := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hsym]
      simp only [a, b, c]
      ring
    linarith
  rw [sq_abs]
  by_cases hc0 : c = 0
  · by_cases hb0 : b = 0
    · simp [hb0, hc0]
    · exfalso
      have hbad := hquad ((a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero] at hbad
      have hmul : 2 * ((a + 1) / (2 * b)) * b = a + 1 := by
        field_simp [hb0]
      linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h0 := hquad (b / c)
    have hmul : c * (a - 2 * (b / c) * b + (b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp [hc0]
      ring
    have hprod : 0 ≤ a * c - b ^ 2 := by
      rw [← hmul]
      exact mul_nonneg hc h0
    linarith

private structure OmegaSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) where
  val : (LinearMap.ker T.toLinearMap)ᗮ

private lemma OmegaSubspace.ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ}
    {hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ}
    {u v : OmegaSubspace T hT_symm hT_nn} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  congr

private noncomputable instance instAddCommGroupOmegaSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    AddCommGroup (OmegaSubspace T hT_symm hT_nn) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul z u := ⟨z • u.val⟩
  add_assoc u v w := OmegaSubspace.ext (add_assoc u.val v.val w.val)
  zero_add u := OmegaSubspace.ext (zero_add u.val)
  add_zero u := OmegaSubspace.ext (add_zero u.val)
  nsmul_zero u := OmegaSubspace.ext (zero_nsmul u.val)
  nsmul_succ n u := OmegaSubspace.ext (succ_nsmul u.val n)
  sub_eq_add_neg u v := OmegaSubspace.ext (sub_eq_add_neg u.val v.val)
  zsmul_zero' u := OmegaSubspace.ext (zero_zsmul u.val)
  zsmul_succ' n u := OmegaSubspace.ext (by
    change ((n : ℤ) + 1) • u.val = (n : ℤ) • u.val + u.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n u := OmegaSubspace.ext (by
    change (Int.negSucc n : ℤ) • u.val = -((n.succ : ℤ) • u.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel u := OmegaSubspace.ext (neg_add_cancel u.val)
  add_comm u v := OmegaSubspace.ext (add_comm u.val v.val)

private noncomputable instance instModuleOmegaSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    Module ℝ (OmegaSubspace T hT_symm hT_nn) where
  smul c u := ⟨c • u.val⟩
  one_smul u := OmegaSubspace.ext (one_smul ℝ u.val)
  mul_smul c d u := OmegaSubspace.ext (mul_smul c d u.val)
  smul_zero c := OmegaSubspace.ext (smul_zero c)
  smul_add c u v := OmegaSubspace.ext (smul_add c u.val v.val)
  add_smul c d u := OmegaSubspace.ext (add_smul c d u.val)
  zero_smul u := OmegaSubspace.ext (zero_smul ℝ u.val)

private noncomputable def omegaAddGroupNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    AddGroupNorm (OmegaSubspace T hT_symm hT_nn) where
  toFun u := Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ
  map_zero' := by
    change Real.sqrt ⟪(0 : H), T 0⟫_ℝ = 0
    simp
  add_le' u v := by
    change Real.sqrt ⟪u.val.1 + v.val.1, T (u.val.1 + v.val.1)⟫_ℝ ≤
      Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ + Real.sqrt ⟪v.val.1, T v.val.1⟫_ℝ
    have hcs : ⟪u.val.1, T v.val.1⟫_ℝ ≤
        Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ * Real.sqrt ⟪v.val.1, T v.val.1⟫_ℝ := by
      calc ⟪u.val.1, T v.val.1⟫_ℝ
          ≤ |⟪u.val.1, T v.val.1⟫_ℝ| := le_abs_self _
        _ = Real.sqrt (|⟪u.val.1, T v.val.1⟫_ℝ| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt (⟪u.val.1, T u.val.1⟫_ℝ * ⟪v.val.1, T v.val.1⟫_ℝ) :=
            Real.sqrt_le_sqrt
              (inner_symmetric_nonneg_cauchy_schwarz hT_symm hT_nn u.val.1 v.val.1)
        _ = Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ * Real.sqrt ⟪v.val.1, T v.val.1⟫_ℝ :=
            Real.sqrt_mul (hT_nn u.val.1) _
    have hsym : ⟪v.val.1, T u.val.1⟫_ℝ = ⟪u.val.1, T v.val.1⟫_ℝ := by
      rw [real_inner_comm, hT_symm u.val.1 v.val.1]
    have hsq : ⟪u.val.1 + v.val.1, T (u.val.1 + v.val.1)⟫_ℝ ≤
        (Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ + Real.sqrt ⟪v.val.1, T v.val.1⟫_ℝ) ^ 2 := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
      have h1 : (Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ) ^ 2 = ⟪u.val.1, T u.val.1⟫_ℝ :=
        Real.sq_sqrt (hT_nn u.val.1)
      have h2 : (Real.sqrt ⟪v.val.1, T v.val.1⟫_ℝ) ^ 2 = ⟪v.val.1, T v.val.1⟫_ℝ :=
        Real.sq_sqrt (hT_nn v.val.1)
      nlinarith
    calc Real.sqrt ⟪u.val.1 + v.val.1, T (u.val.1 + v.val.1)⟫_ℝ
        ≤ Real.sqrt ((Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ + Real.sqrt ⟪v.val.1, T v.val.1⟫_ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ + Real.sqrt ⟪v.val.1, T v.val.1⟫_ℝ :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  neg' u := by
    change Real.sqrt ⟪-u.val.1, T (-u.val.1)⟫_ℝ = Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ
    simp
  eq_zero_of_map_eq_zero' u hu := by
    change Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ = 0 at hu
    have hle : ⟪u.val.1, T u.val.1⟫_ℝ ≤ 0 := (Real.sqrt_eq_zero (hT_nn u.val.1)).mp hu ▸ le_rfl
    have heq : ⟪u.val.1, T u.val.1⟫_ℝ = 0 := le_antisymm hle (hT_nn u.val.1)
    have hTu : T u.val.1 = 0 := by
      refine ext_inner_left ℝ fun w ↦ ?_
      have hcs := inner_symmetric_nonneg_cauchy_schwarz hT_symm hT_nn w u.val.1
      rw [heq, mul_zero] at hcs
      have habs : |⟪w, T u.val.1⟫_ℝ| = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      rw [abs_eq_zero.mp habs, inner_zero_right]
    have hmem_ker : u.val.1 ∈ LinearMap.ker T.toLinearMap := hTu
    have hmem_bot : u.val.1 ∈ (⊥ : Submodule ℝ H) := by
      rw [← Submodule.inf_orthogonal_eq_bot (LinearMap.ker T.toLinearMap)]
      exact ⟨hmem_ker, u.val.2⟩
    exact OmegaSubspace.ext (Subtype.ext ((Submodule.mem_bot (R := ℝ)).mp hmem_bot))

private noncomputable instance instNormedAddCommGroupOmegaSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H)
    (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    NormedAddCommGroup (OmegaSubspace T hT_symm hT_nn) :=
  (omegaAddGroupNorm T hT_symm hT_nn).toNormedAddCommGroup

private noncomputable instance instNormedSpaceOmegaSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H)
    (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    NormedSpace ℝ (OmegaSubspace T hT_symm hT_nn) where
  norm_smul_le a u := by
    change Real.sqrt ⟪a • u.val.1, T (a • u.val.1)⟫_ℝ ≤
      ‖a‖ * Real.sqrt ⟪u.val.1, T u.val.1⟫_ℝ
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma omegaSubspace_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) (u : OmegaSubspace T hT_symm hT_nn) :
    ‖u‖ ^ 2 = ⟪u.val.1, T u.val.1⟫_ℝ :=
  Real.sq_sqrt (hT_nn u.val.1)

private lemma projOmega_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (x : H) :
    ⟪x - (LinearMap.ker T.toLinearMap).starProjection x,
      T (x - (LinearMap.ker T.toLinearMap).starProjection x)⟫_ℝ = ⟪x, T x⟫_ℝ := by
  let V := LinearMap.ker T.toLinearMap
  have hz_ker : T (V.starProjection x) = 0 := V.starProjection_apply_mem x
  have h1 : ⟪x, T (V.starProjection x)⟫_ℝ = 0 := by rw [hz_ker, inner_zero_right]
  have h2 : ⟪V.starProjection x, T x⟫_ℝ = 0 := by
    rw [← hT_symm (V.starProjection x) x, hz_ker, inner_zero_left]
  have h3 : ⟪V.starProjection x, T (V.starProjection x)⟫_ℝ = 0 := by rw [hz_ker, inner_zero_right]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
  ring

private noncomputable def projOmegaCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    H →L[ℝ] OmegaSubspace T hT_symm hT_nn :=
  let V := LinearMap.ker T.toLinearMap
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x - V.starProjection x, V.sub_starProjection_mem_orthogonal x⟩
      map_add' := fun x y ↦ OmegaSubspace.ext (Subtype.ext (by
        change (x + y) - V.starProjection (x + y) =
          (x - V.starProjection x) + (y - V.starProjection y)
        rw [map_add]
        abel))
      map_smul' := fun c x ↦ OmegaSubspace.ext (Subtype.ext (by
        change (c • x) - V.starProjection (c • x) = c • (x - V.starProjection x)
        rw [map_smul, smul_sub])) }
    (Real.sqrt ‖T‖)
    fun x ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have hsq : ⟪x - V.starProjection x, T (x - V.starProjection x)⟫_ℝ ≤
          (Real.sqrt ‖T‖ * ‖x‖) ^ 2 := by
        rw [projOmega_inner_eq T hT_symm x, mul_pow, Real.sq_sqrt (norm_nonneg T)]
        calc ⟪x, T x⟫_ℝ
            ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm x (T x)
          _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
          _ = ‖T‖ * ‖x‖ ^ 2 := by ring
      exact (omegaSubspace_norm_sq T hT_symm hT_nn _).symm ▸ hsq

private lemma projOmegaCLM_dist_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) (x y : H) :
    dist (projOmegaCLM T hT_symm hT_nn x) (projOmegaCLM T hT_symm hT_nn y) ^ 2 =
      ⟪x - y, T (x - y)⟫_ℝ := by
  rw [dist_eq_norm, ← map_sub, omegaSubspace_norm_sq]
  exact projOmega_inner_eq T hT_symm (x - y)

end Helpers

/-! ### Universal Approximation of Stationary MMOs -/

section StationaryMMOApproximation

/-- **Universal approximation of stationary MMOs**: let $A$ be a stationary maximally monotone
operator on $\mathcal{H} = \mathbb{R}^K$, let $S \subseteq \mathcal{H}$ be compact, let
$\varepsilon > 0$, and let $\mathcal{F}$ be an allowable activation dictionary. Then there exists a
nonexpansive neural network $Q_\varepsilon \in \mathcal{N}_{\mathcal{F}}(\mathcal{H}, \mathcal{H})$
such that $A_\varepsilon = \bigl(\frac{\mathrm{Id} + Q_\varepsilon}{2}\bigr)^{-1} - \mathrm{Id}$
satisfies:
1. $\|J_A(x) - J_{A_\varepsilon}(x)\| \le \varepsilon$ for all $x \in S$;
2. for all $x, y \in \mathcal{H}$ with $y \in A(x)$ and $x + y \in S$, there exist $x_\varepsilon,
   y_\varepsilon \in \mathcal{H}$ with $y_\varepsilon \in A_\varepsilon(x_\varepsilon)$,
   $\|x - x_\varepsilon\| \le \varepsilon$, and $\|y - y_\varepsilon\| \le \varepsilon$. -/
theorem theorem_2_16 {K : ℕ} {A : EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))}
    (hA : IsStationaryMMO (fun _ : Fin K ↦ ℝ) A)
    {S : Set (EuclideanSpace ℝ (Fin K))} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K,
      NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps ∧
        let A_eps := opFromNonexpansive Q_eps.eval
        (∀ x ∈ S, ‖MonotoneOperator.resolvent A 1 x - MonotoneOperator.resolvent A_eps 1 x‖ ≤ ε) ∧
        (∀ x y : EuclideanSpace ℝ (Fin K), y ∈ A x → x + y ∈ S →
          ∃ x_eps y_eps : EuclideanSpace ℝ (Fin K),
            y_eps ∈ A_eps x_eps ∧ ‖x - x_eps‖ ≤ ε ∧ ‖y - y_eps‖ ≤ ε) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_nat_pos
  · let Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin 0)) 0 :=
      NeuralNetwork.EuclidNN.constNet 0
    have hQ_lip : LipschitzWith 1 Q_eps.eval :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Q_eps]
    have hQ_in : NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps :=
      ⟨NeuralNetwork.EuclidNN.usesDict_constNet hF 0, fun _ _ ↦ trivial,
        hQ_lip.lipschitzOnWith⟩
    have hres : ∀ x ∈ S,
        ‖MonotoneOperator.resolvent A 1 x -
          MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1 x‖ ≤ ε := by
      intro x _
      have heq : MonotoneOperator.resolvent A 1 x =
          MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1 x := by
        ext i
        exact Fin.elim0 i
      rw [heq, sub_self, norm_zero]
      exact hε.le
    exact ⟨Q_eps, hQ_in, hres, graph_approx_of_resolvent_approx hA.isMaximalMonotone hQ_lip hres⟩
  · obtain ⟨hA_max, P, Ω, hΩ_sa, hΩ_nn, hP_id, hΩ_norm, hineq⟩ :=
      (isStationaryMMO_iff_resolvent).mp hA
    have hΩ_symm : ∀ (k : Fin K) (u v : EuclideanSpace ℝ (Fin K)),
        ⟪Ω k u, v⟫_ℝ = ⟪u, Ω k v⟫_ℝ :=
      fun k ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hΩ_sa k)
    let Q : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
      fun x ↦ (2 : ℝ) • MonotoneOperator.resolvent A 1 x - x
    have hJA_eq : ∀ x : EuclideanSpace ℝ (Fin K),
        MonotoneOperator.resolvent A 1 x = (1 / 2 : ℝ) • (x + Q x) := fun x ↦ by
      simp only [Q]
      rw [show x + ((2 : ℝ) • MonotoneOperator.resolvent A 1 x - x) =
        (2 : ℝ) • MonotoneOperator.resolvent A 1 x by abel, smul_smul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    have hPQ_bound : ∀ (k : Fin K) (x y : EuclideanSpace ℝ (Fin K)),
        |P k (Q x - Q y)| ^ 2 ≤ ⟪x - y, Ω k (x - y)⟫_ℝ := fun k x y ↦ by
      have hrew : Q x - Q y =
          (2 : ℝ) • MonotoneOperator.resolvent A 1 x - x -
            (2 : ℝ) • MonotoneOperator.resolvent A 1 y + y := by
        simp only [Q]
        abel
      rw [hrew, ← Real.norm_eq_abs]
      exact hineq k x y
    let p : Fin K → EuclideanSpace ℝ (Fin K) := fun k ↦ (P k).adjoint 1
    have hp_inner : ∀ (k : Fin K) (v : EuclideanSpace ℝ (Fin K)), P k v = ⟪p k, v⟫_ℝ :=
      fun k v ↦ by
        change P k v = ⟪(P k).adjoint 1, v⟫_ℝ
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp
    have hparseval : ∀ v : EuclideanSpace ℝ (Fin K), ‖v‖ ^ 2 = ∑ k : Fin K, (P k v) ^ 2 :=
      fun v ↦ by
        calc ‖v‖ ^ 2
            = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
          _ = ⟪v, (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) v⟫_ℝ := rfl
          _ = ⟪v, (∑ k : Fin K, (P k).adjoint.comp (P k)) v⟫_ℝ := by rw [← hP_id]
          _ = ⟪v, ∑ k : Fin K, (P k).adjoint (P k v)⟫_ℝ := by
              simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
          _ = ∑ k : Fin K, ⟪v, (P k).adjoint (P k v)⟫_ℝ := inner_sum _ _ _
          _ = ∑ k : Fin K, ⟪P k v, P k v⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦ ContinuousLinearMap.adjoint_inner_right (P k) _ _
          _ = ∑ k : Fin K, (P k v) ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hreconstruct : ∀ v : EuclideanSpace ℝ (Fin K), v = ∑ k : Fin K, P k v • p k :=
      fun v ↦ by
        symm
        refine ext_inner_right ℝ fun w ↦ ?_
        calc ⟪∑ k : Fin K, P k v • p k, w⟫_ℝ
            = ∑ k : Fin K, ⟪P k v • p k, w⟫_ℝ := sum_inner _ _ _
          _ = ∑ k : Fin K, P k v * ⟪p k, w⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
          _ = ∑ k : Fin K, ⟪P k v, P k w⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦ by
                simp only [hp_inner k w, RCLike.inner_apply, conj_trivial, mul_comm]
          _ = ∑ k : Fin K, ⟪v, (P k).adjoint (P k w)⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦
                (ContinuousLinearMap.adjoint_inner_right (P k) _ _).symm
          _ = ⟪v, ∑ k : Fin K, (P k).adjoint (P k w)⟫_ℝ := (inner_sum _ _ _).symm
          _ = ⟪v, (∑ k : Fin K, (P k).adjoint.comp (P k)) w⟫_ℝ := by
              simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
          _ = ⟪v, w⟫_ℝ := by rw [hP_id]; rfl
    have hbessel : ∀ c : Fin K → ℝ, ‖∑ k : Fin K, c k • p k‖ ^ 2 ≤ ∑ k : Fin K, c k ^ 2 :=
      fun c ↦ by
        let u : EuclideanSpace ℝ (Fin K) := ∑ k : Fin K, c k • p k
        change ‖u‖ ^ 2 ≤ ∑ k : Fin K, c k ^ 2
        by_cases hu : u = 0
        · rw [hu, norm_zero, sq, zero_mul]
          exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k)
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have hu_sq : ‖u‖ ^ 2 = ∑ k : Fin K, c k * P k u := by
            calc ‖u‖ ^ 2
                = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
              _ = ∑ k : Fin K, ⟪c k • p k, u⟫_ℝ := sum_inner _ _ _
              _ = ∑ k : Fin K, c k * ⟪p k, u⟫_ℝ :=
                  Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
              _ = ∑ k : Fin K, c k * P k u :=
                  Finset.sum_congr rfl fun k _ ↦ by rw [hp_inner k u]
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ c (fun k ↦ P k u)
          have hsqrt_u : Real.sqrt (∑ k : Fin K, (P k u) ^ 2) = ‖u‖ := by
            rw [← hparseval u, Real.sqrt_sq (norm_nonneg u)]
          rw [← hu_sq, hsqrt_u, sq] at hcs
          have hnorm_le : ‖u‖ ≤ Real.sqrt (∑ k : Fin K, c k ^ 2) :=
            le_of_mul_le_mul_right hcs hu_pos
          calc ‖u‖ ^ 2
              ≤ (Real.sqrt (∑ k : Fin K, c k ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg u) hnorm_le 2
            _ = ∑ k : Fin K, c k ^ 2 :=
                Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k))
    let h : Fin K → EuclideanSpace ℝ (Fin K) → ℝ := fun k x ↦ P k (Q x)
    let proj : (k : Fin K) →
        EuclideanSpace ℝ (Fin K) →L[ℝ] OmegaSubspace (Ω k) (hΩ_symm k) (hΩ_nn k) :=
      fun k ↦ projOmegaCLM (Ω k) (hΩ_symm k) (hΩ_nn k)
    let hTilde : (k : Fin K) → OmegaSubspace (Ω k) (hΩ_symm k) (hΩ_nn k) → ℝ :=
      fun k u ↦ h k u.val.1
    have hh_comp : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin K)), h k x = hTilde k (proj k x) :=
      fun k x ↦ by
        have hdiff_ker : x - (proj k x).val.1 ∈ LinearMap.ker (Ω k).toLinearMap := by
          change x - (x - (LinearMap.ker (Ω k).toLinearMap).starProjection x) ∈
            LinearMap.ker (Ω k).toLinearMap
          rw [sub_sub_cancel]
          exact (LinearMap.ker (Ω k).toLinearMap).starProjection_apply_mem x
        have hΩ_zero : Ω k (x - (proj k x).val.1) = 0 := hdiff_ker
        have hsq_le : |h k x - hTilde k (proj k x)| ^ 2 ≤ 0 := by
          calc |h k x - hTilde k (proj k x)| ^ 2
              = |P k (Q x - Q (proj k x).val.1)| ^ 2 := by simp only [h, hTilde, map_sub]
            _ ≤ ⟪x - (proj k x).val.1, Ω k (x - (proj k x).val.1)⟫_ℝ :=
                hPQ_bound k x (proj k x).val.1
            _ = 0 := by rw [hΩ_zero, inner_zero_right]
        have habs0 : |h k x - hTilde k (proj k x)| = 0 :=
          sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
        exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    have hhTilde_lip : ∀ k : Fin K, LipschitzWith 1 (hTilde k) := fun k ↦ by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      simp only [NNReal.coe_one, one_mul]
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [Real.dist_eq, sq_abs]
      have hu_eq : proj k u.val.1 = u := by
        apply OmegaSubspace.ext
        apply Subtype.ext
        change u.val.1 - (LinearMap.ker (Ω k).toLinearMap).starProjection u.val.1 = u.val.1
        have hz : (LinearMap.ker (Ω k).toLinearMap).orthogonalProjectionOnto u.val.1 = 0 :=
          (LinearMap.ker (Ω k).toLinearMap).orthogonalProjectionOnto_eq_zero_iff.mpr u.val.2
        rw [Submodule.starProjection_apply, hz, Submodule.coe_zero, sub_zero]
      have hv_eq : proj k v.val.1 = v := by
        apply OmegaSubspace.ext
        apply Subtype.ext
        change v.val.1 - (LinearMap.ker (Ω k).toLinearMap).starProjection v.val.1 = v.val.1
        have hz : (LinearMap.ker (Ω k).toLinearMap).orthogonalProjectionOnto v.val.1 = 0 :=
          (LinearMap.ker (Ω k).toLinearMap).orthogonalProjectionOnto_eq_zero_iff.mpr v.val.2
        rw [Submodule.starProjection_apply, hz, Submodule.coe_zero, sub_zero]
      calc (hTilde k u - hTilde k v) ^ 2
          = |P k (Q u.val.1 - Q v.val.1)| ^ 2 := by simp only [hTilde, h, map_sub, sq_abs]
        _ ≤ ⟪u.val.1 - v.val.1, Ω k (u.val.1 - v.val.1)⟫_ℝ := hPQ_bound k u.val.1 v.val.1
        _ = dist (proj k u.val.1) (proj k v.val.1) ^ 2 :=
            (projOmegaCLM_dist_sq (Ω k) (hΩ_symm k) (hΩ_nn k) u.val.1 v.val.1).symm
        _ = dist u v ^ 2 := by rw [hu_eq, hv_eq]
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_nat_pos
    have hδ_pos : 0 < 2 * ε / Real.sqrt K := div_pos (mul_pos two_pos hε) (Real.sqrt_pos.mpr hK_pos)
    have happrox_k : ∀ k : Fin K,
        ∃ netk : NeuralNetwork.EuclidNN (OmegaSubspace (Ω k) (hΩ_symm k) (hΩ_nn k)) 1,
          NeuralNetwork.InScalarNNClass F _ netk ∧
            ∀ u ∈ (proj k) '' S, |hTilde k u - netk.evalScalar u| ≤ 2 * ε / Real.sqrt K :=
      fun k ↦ corollary_2_14 (hhTilde_lip k) (hS.image (proj k).continuous) hδ_pos hF
    choose netTilde hnetTilde using happrox_k
    let net : Fin K → NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) 1 :=
      fun k ↦ (netTilde k).precompCLM (proj k)
    let W_out : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
      { toFun := fun z ↦ ∑ k : Fin K, z k • p k
        map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        cont := by
          classical
          induction (Finset.univ : Finset (Fin K)) using Finset.induction with
          | empty => simpa using continuous_const
          | insert k s hk ih =>
            simp_rw [Finset.sum_insert hk]
            exact (((continuous_apply k).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ))).smul continuous_const).add ih }
    let Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K :=
      (NeuralNetwork.EuclidNN.parallelFin net).postcompCLM W_out
    have hQ_eval : ∀ x : EuclideanSpace ℝ (Fin K),
        Q_eps.eval x = ∑ k : Fin K, (net k).evalScalar x • p k := fun x ↦ by
      simp only [Q_eps, NeuralNetwork.EuclidNN.eval_postcompCLM, W_out,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        NeuralNetwork.EuclidNN.eval_parallelFin]
    have hQ_dict : Q_eps.UsesDict F :=
      NeuralNetwork.EuclidNN.usesDict_postcompCLM hF _ W_out
        (NeuralNetwork.EuclidNN.usesDict_parallelFin hF net fun k ↦
          (netTilde k).usesDict_precompCLM (proj k) (hnetTilde k).1.1)
    have hQ_lip : LipschitzWith 1 Q_eps.eval := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have hdiff : Q_eps.eval x - Q_eps.eval y =
          ∑ k : Fin K, ((net k).evalScalar x - (net k).evalScalar y) • p k := by
        rw [hQ_eval x, hQ_eval y, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
      have hterm : ∀ k : Fin K,
          ((net k).evalScalar x - (net k).evalScalar y) ^ 2 ≤ ⟪x - y, Ω k (x - y)⟫_ℝ := fun k ↦ by
        rw [← sq_abs, ← Real.dist_eq]
        have h1 : dist ((net k).evalScalar x) ((net k).evalScalar y) ≤
            dist (proj k x) (proj k y) := by
          simpa [net] using (hnetTilde k).1.2.dist_le_mul (proj k x) (proj k y)
        calc dist ((net k).evalScalar x) ((net k).evalScalar y) ^ 2
            ≤ dist (proj k x) (proj k y) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
          _ = ⟪x - y, Ω k (x - y)⟫_ℝ :=
              projOmegaCLM_dist_sq (Ω k) (hΩ_symm k) (hΩ_nn k) x y
      calc ‖Q_eps.eval x - Q_eps.eval y‖ ^ 2
          = ‖∑ k : Fin K, ((net k).evalScalar x - (net k).evalScalar y) • p k‖ ^ 2 := by rw [hdiff]
        _ ≤ ∑ k : Fin K, ((net k).evalScalar x - (net k).evalScalar y) ^ 2 := hbessel _
        _ ≤ ∑ k : Fin K, ⟪x - y, Ω k (x - y)⟫_ℝ := Finset.sum_le_sum fun k _ ↦ hterm k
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
    have hQ_in : NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps :=
      ⟨hQ_dict, fun _ _ ↦ trivial, hQ_lip.lipschitzOnWith⟩
    have hres : ∀ x ∈ S,
        ‖MonotoneOperator.resolvent A 1 x -
          MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1 x‖ ≤ ε := by
      intro x hxS
      refine le_of_sq_le_sq ?_ hε.le
      rw [resolvent_opFromNonexpansive hQ_lip, hJA_eq x]
      have hdiff_res : (1 / 2 : ℝ) • (x + Q x) - (1 / 2 : ℝ) • (x + Q_eps.eval x) =
          (1 / 2 : ℝ) • (Q x - Q_eps.eval x) := by
        rw [← smul_sub]
        congr 1
        abel
      have hdiff_Q : Q x - Q_eps.eval x =
          ∑ k : Fin K, (h k x - (net k).evalScalar x) • p k := by
        conv_lhs => rw [hreconstruct (Q x), hQ_eval x]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
      have hterm : ∀ k : Fin K,
          (h k x - (net k).evalScalar x) ^ 2 ≤ (2 * ε / Real.sqrt K) ^ 2 := fun k ↦ by
        rw [← sq_abs]
        have hk := (hnetTilde k).2 (proj k x) ⟨x, hxS, rfl⟩
        rw [← hh_comp k x] at hk
        exact pow_le_pow_left₀ (abs_nonneg _) hk 2
      calc ‖(1 / 2 : ℝ) • (x + Q x) - (1 / 2 : ℝ) • (x + Q_eps.eval x)‖ ^ 2
          = ‖(1 / 2 : ℝ) • (Q x - Q_eps.eval x)‖ ^ 2 := by rw [hdiff_res]
        _ = (1 / 4 : ℝ) * ‖Q x - Q_eps.eval x‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
            norm_num
        _ = (1 / 4 : ℝ) * ‖∑ k : Fin K, (h k x - (net k).evalScalar x) • p k‖ ^ 2 := by
            rw [hdiff_Q]
        _ ≤ (1 / 4 : ℝ) * ∑ k : Fin K, (h k x - (net k).evalScalar x) ^ 2 :=
            mul_le_mul_of_nonneg_left (hbessel _) (by norm_num)
        _ ≤ (1 / 4 : ℝ) * ∑ _k : Fin K, (2 * ε / Real.sqrt K) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by norm_num)
        _ = ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
              Real.sq_sqrt hK_pos.le]
            have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
            field_simp [hK_ne]
            ring
    exact ⟨Q_eps, hQ_in, hres, graph_approx_of_resolvent_approx hA_max hQ_lip hres⟩

/-- **Uniform resolvent approximation of stationary MMOs**: for any stationary MMO $A$ on
$\mathbb{R}^K$, any compact subset $S \subseteq \mathbb{R}^K$, any $\varepsilon > 0$, and any
allowable activation dictionary $\mathcal{F}$, there exists $Q_\varepsilon \in
\mathcal{N}_{\mathcal{F}}(\mathbb{R}^K, \mathbb{R}^K)$ such that
$\|J_A(x) - J_{A_\varepsilon}(x)\| \le \varepsilon$ for all $x \in S$. -/
theorem theorem_2_16_i {K : ℕ} {A : EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))}
    (hA : IsStationaryMMO (fun _ : Fin K ↦ ℝ) A)
    {S : Set (EuclideanSpace ℝ (Fin K))} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K,
      NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps ∧
        ∀ x ∈ S,
          ‖MonotoneOperator.resolvent A 1 x -
            MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1 x‖ ≤ ε := by
  obtain ⟨Q_eps, hQ_in, hres, -⟩ := theorem_2_16 hA hS hε hF
  exact ⟨Q_eps, hQ_in, hres⟩

/-- **Graph approximation of stationary MMOs**: for any stationary MMO $A$ on $\mathbb{R}^K$, any
compact subset $S \subseteq \mathbb{R}^K$, any $\varepsilon > 0$, and any allowable activation
dictionary $\mathcal{F}$, there exists $Q_\varepsilon \in
\mathcal{N}_{\mathcal{F}}(\mathbb{R}^K, \mathbb{R}^K)$ such that every $(x, y) \in \mathrm{gra}(A)$
with $x + y \in S$ admits $(x_\varepsilon, y_\varepsilon) \in \mathrm{gra}(A_\varepsilon)$ with
$\|x - x_\varepsilon\| \le \varepsilon$ and $\|y - y_\varepsilon\| \le \varepsilon$. -/
theorem theorem_2_16_ii {K : ℕ} {A : EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))}
    (hA : IsStationaryMMO (fun _ : Fin K ↦ ℝ) A)
    {S : Set (EuclideanSpace ℝ (Fin K))} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K,
      NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps ∧
        ∀ x y : EuclideanSpace ℝ (Fin K), y ∈ A x → x + y ∈ S →
          ∃ x_eps y_eps : EuclideanSpace ℝ (Fin K),
            y_eps ∈ opFromNonexpansive Q_eps.eval x_eps ∧ ‖x - x_eps‖ ≤ ε ∧ ‖y - y_eps‖ ≤ ε := by
  obtain ⟨Q_eps, hQ_in, -, hgra⟩ := theorem_2_16 hA hS hε hF
  exact ⟨Q_eps, hQ_in, hgra⟩

end StationaryMMOApproximation

/-! ### Convex Combinations of Stationary MMOs and Sharpness -/

section ConvexCombinationsAndSharpness

/-- **Firm nonexpansiveness of convex combinations of stationary MMO resolvents**: if
$(\omega_i)_{1 \le i \le I} \in (0, 1]^I$ satisfies $\sum_{i=1}^I \omega_i = 1$ and each $A_i$ is a
stationary MMO on $\mathbb{R}^K$, then $J_{\mathrm{comb}} = \sum_{i=1}^I \omega_i J_{A_i}$ is
firmly nonexpansive, and $A_{\mathrm{comb}} = J_{\mathrm{comb}}^{-1} - \mathrm{Id}$ is maximally
monotone with unit resolvent $J_{\mathrm{comb}}$. -/
theorem isFirmlyNonexpansive_convexComb_resolvent {K I : ℕ} {ω : Fin I → ℝ}
    (hω_pos : ∀ i : Fin I, ω i ∈ Set.Ioc 0 1) (hω_sum : ∑ i : Fin I, ω i = 1)
    {A : Fin I → EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))}
    (hA : ∀ i : Fin I, IsStationaryMMO (fun _ : Fin K ↦ ℝ) (A i)) :
    let J_comb : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
      fun x ↦ ∑ i : Fin I, ω i • MonotoneOperator.resolvent (A i) 1 x
    let A_comb := opFromNonexpansive (fun x ↦ (2 : ℝ) • J_comb x - x)
    IsFirmlyNonexpansive J_comb ∧
      MonotoneOperator.IsMaximalMonotone A_comb ∧
      MonotoneOperator.resolvent A_comb 1 = J_comb := by
  intro J_comb A_comb
  have hJ_firm : IsFirmlyNonexpansive J_comb :=
    MonotoneOperator.isFirmlyNonexpansive_sum_smul (fun i _ ↦ (hω_pos i).1.le) hω_sum
      fun i _ ↦ (hA i).isMaximalMonotone.isFirmlyNonexpansive_resolvent one_pos
  have hQ_lip : LipschitzWith 1 (fun x ↦ (2 : ℝ) • J_comb x - x) :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp hJ_firm
  have hA_max : MonotoneOperator.IsMaximalMonotone A_comb :=
    isMaximalMonotone_opFromNonexpansive hQ_lip
  have hres_eq : MonotoneOperator.resolvent A_comb 1 = J_comb := by
    rw [resolvent_opFromNonexpansive hQ_lip]
    funext x
    rw [show x + ((2 : ℝ) • J_comb x - x) = (2 : ℝ) • J_comb x by abel, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact ⟨hJ_firm, hA_max, hres_eq⟩

/-- **Universal approximation for convex combinations of stationary MMOs**: for any convex
combination $J_{\mathrm{comb}} = \sum_{i=1}^I \omega_i J_{A_i}$ of stationary MMO resolvents on
$\mathbb{R}^K$ with $\omega_i \in (0, 1]$ and $\sum_{i=1}^I \omega_i = 1$, the induced maximally
monotone operator $A_{\mathrm{comb}} = J_{\mathrm{comb}}^{-1} - \mathrm{Id}$ admits a nonexpansive
network approximation $Q_\varepsilon \in \mathcal{N}_{\mathcal{F}}(\mathbb{R}^K, \mathbb{R}^K)$
achieving both uniform resolvent error $\le \varepsilon$ on any compact $S \subseteq \mathbb{R}^K$
and $\varepsilon$-graph approximation on $x + y \in S$. -/
theorem corollary_2_17 {K I : ℕ} {ω : Fin I → ℝ}
    (hω_pos : ∀ i : Fin I, ω i ∈ Set.Ioc 0 1) (hω_sum : ∑ i : Fin I, ω i = 1)
    {A : Fin I → EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))}
    (hA : ∀ i : Fin I, IsStationaryMMO (fun _ : Fin K ↦ ℝ) (A i))
    {S : Set (EuclideanSpace ℝ (Fin K))} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    let J_comb : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
      fun x ↦ ∑ i : Fin I, ω i • MonotoneOperator.resolvent (A i) 1 x
    let A_comb := opFromNonexpansive (fun x ↦ (2 : ℝ) • J_comb x - x)
    MonotoneOperator.IsMaximalMonotone A_comb ∧
      MonotoneOperator.resolvent A_comb 1 = J_comb ∧
      ∃ Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K,
        NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps ∧
          let A_eps := opFromNonexpansive Q_eps.eval
          (∀ x ∈ S, ‖MonotoneOperator.resolvent A_comb 1 x -
            MonotoneOperator.resolvent A_eps 1 x‖ ≤ ε) ∧
          (∀ x y : EuclideanSpace ℝ (Fin K), y ∈ A_comb x → x + y ∈ S →
            ∃ x_eps y_eps : EuclideanSpace ℝ (Fin K),
              y_eps ∈ A_eps x_eps ∧ ‖x - x_eps‖ ≤ ε ∧ ‖y - y_eps‖ ≤ ε) := by
  intro J_comb A_comb
  obtain ⟨_, hA_max, hres_comb⟩ := isFirmlyNonexpansive_convexComb_resolvent hω_pos hω_sum hA
  have happrox_i : ∀ i : Fin I,
      ∃ Qi : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K,
        NeuralNetwork.InNNClass F Set.univ Set.univ Qi ∧
          ∀ x ∈ S,
            ‖MonotoneOperator.resolvent (A i) 1 x -
              MonotoneOperator.resolvent (opFromNonexpansive Qi.eval) 1 x‖ ≤ ε :=
    fun i ↦ theorem_2_16_i (hA i) hS hε hF
  choose Q hQ using happrox_i
  let Q_eps := NeuralNetwork.EuclidNN.weightedSum ω Q
  have hQ_dict : Q_eps.UsesDict F :=
    NeuralNetwork.EuclidNN.usesDict_weightedSum hF ω Q fun i ↦ (hQ i).1.1
  have hQ_lip : LipschitzWith 1 Q_eps.eval := by
    have heval : Q_eps.eval = fun x ↦ ∑ i : Fin I, ω i • (Q i).eval x :=
      funext fun x ↦ NeuralNetwork.EuclidNN.eval_weightedSum ω Q x
    rw [heval]
    exact MonotoneOperator.lipschitzWith_one_sum_smul (fun i _ ↦ (hω_pos i).1.le) hω_sum
      fun i _ ↦ lipschitzOnWith_univ.mp (hQ i).1.2.2
  have hQ_in : NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps :=
    ⟨hQ_dict, fun _ _ ↦ trivial, hQ_lip.lipschitzOnWith⟩
  have hres : ∀ x ∈ S,
      ‖MonotoneOperator.resolvent A_comb 1 x -
        MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1 x‖ ≤ ε := by
    intro x hxS
    have hQ_eval : Q_eps.eval x = ∑ i : Fin I, ω i • (Q i).eval x :=
      NeuralNetwork.EuclidNN.eval_weightedSum ω Q x
    rw [hres_comb, resolvent_opFromNonexpansive hQ_lip]
    dsimp only
    rw [hQ_eval]
    have hsum_res :
        (1 / 2 : ℝ) • (x + ∑ i : Fin I, ω i • (Q i).eval x) =
          ∑ i : Fin I, ω i • MonotoneOperator.resolvent (opFromNonexpansive (Q i).eval) 1 x := by
      have hx_sum : x = ∑ i : Fin I, ω i • x := by
        rw [← Finset.sum_smul, hω_sum, one_smul]
      calc (1 / 2 : ℝ) • (x + ∑ i : Fin I, ω i • (Q i).eval x)
          = (1 / 2 : ℝ) • ((∑ i : Fin I, ω i • x) + ∑ i : Fin I, ω i • (Q i).eval x) := by
            rw [show x + ∑ i : Fin I, ω i • (Q i).eval x =
              (∑ i : Fin I, ω i • x) + ∑ i : Fin I, ω i • (Q i).eval x by rw [← hx_sum]]
        _ = (1 / 2 : ℝ) • ∑ i : Fin I, ω i • (x + (Q i).eval x) := by
            rw [← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ (smul_add (ω i) x ((Q i).eval x)).symm
        _ = ∑ i : Fin I, (1 / 2 : ℝ) • (ω i • (x + (Q i).eval x)) := Finset.smul_sum
        _ = ∑ i : Fin I, ω i • ((1 / 2 : ℝ) • (x + (Q i).eval x)) :=
            Finset.sum_congr rfl fun i _ ↦ smul_comm (1 / 2 : ℝ) (ω i) _
        _ = ∑ i : Fin I, ω i • MonotoneOperator.resolvent (opFromNonexpansive (Q i).eval) 1 x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hQi_lip : LipschitzWith 1 (Q i).eval := lipschitzOnWith_univ.mp (hQ i).1.2.2
            rw [resolvent_opFromNonexpansive hQi_lip]
    rw [hsum_res, ← Finset.sum_sub_distrib]
    have hsub :
        (∑ i : Fin I, (ω i • MonotoneOperator.resolvent (A i) 1 x -
          ω i • MonotoneOperator.resolvent (opFromNonexpansive (Q i).eval) 1 x)) =
          ∑ i : Fin I, ω i • (MonotoneOperator.resolvent (A i) 1 x -
            MonotoneOperator.resolvent (opFromNonexpansive (Q i).eval) 1 x) :=
      Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hsub]
    calc ‖∑ i : Fin I, ω i • (MonotoneOperator.resolvent (A i) 1 x -
            MonotoneOperator.resolvent (opFromNonexpansive (Q i).eval) 1 x)‖
        ≤ ∑ i : Fin I, ‖ω i • (MonotoneOperator.resolvent (A i) 1 x -
            MonotoneOperator.resolvent (opFromNonexpansive (Q i).eval) 1 x)‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin I, ω i * ‖MonotoneOperator.resolvent (A i) 1 x -
            MonotoneOperator.resolvent (opFromNonexpansive (Q i).eval) 1 x‖ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hω_pos i).1.le]
      _ ≤ ∑ i : Fin I, ω i * ε :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ((hQ i).2 x hxS) (hω_pos i).1.le
      _ = ε := by rw [← Finset.sum_mul, hω_sum, one_mul]
  exact ⟨hA_max, hres_comb, Q_eps, hQ_in, hres,
    graph_approx_of_resolvent_approx hA_max hQ_lip hres⟩

/-- **Universal approximation for any MMO whose resolvent is a convex combination of stationary MMO
resolvents**: if $A_{\mathrm{comb}}$ is any maximally monotone operator on $\mathbb{R}^K$ with
$J_{A_{\mathrm{comb}}} = \sum_{i=1}^I \omega_i J_{A_i}$, then $A_{\mathrm{comb}}$ coincides with
$\bigl(\sum_{i=1}^I \omega_i J_{A_i}\bigr)^{-1} - \mathrm{Id}$ and satisfies the same universal
resolvent and graph approximation properties. -/
theorem corollary_2_17_of_resolvent_eq {K I : ℕ} {ω : Fin I → ℝ}
    (hω_pos : ∀ i : Fin I, ω i ∈ Set.Ioc 0 1) (hω_sum : ∑ i : Fin I, ω i = 1)
    {A : Fin I → EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))}
    (hA : ∀ i : Fin I, IsStationaryMMO (fun _ : Fin K ↦ ℝ) (A i))
    {A_comb : EuclideanSpace ℝ (Fin K) → Set (EuclideanSpace ℝ (Fin K))}
    (hA_comb : MonotoneOperator.IsMaximalMonotone A_comb)
    (hJ : MonotoneOperator.resolvent A_comb 1 =
      fun x ↦ ∑ i : Fin I, ω i • MonotoneOperator.resolvent (A i) 1 x)
    {S : Set (EuclideanSpace ℝ (Fin K))} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε)
    {F : NeuralNetwork.ActivationDict} (hF : NeuralNetwork.IsAllowableActivationDict F) :
    ∃ Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin K)) K,
      NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps ∧
        let A_eps := opFromNonexpansive Q_eps.eval
        (∀ x ∈ S, ‖MonotoneOperator.resolvent A_comb 1 x -
          MonotoneOperator.resolvent A_eps 1 x‖ ≤ ε) ∧
        (∀ x y : EuclideanSpace ℝ (Fin K), y ∈ A_comb x → x + y ∈ S →
          ∃ x_eps y_eps : EuclideanSpace ℝ (Fin K),
            y_eps ∈ A_eps x_eps ∧ ‖x - x_eps‖ ≤ ε ∧ ‖y - y_eps‖ ≤ ε) := by
  obtain ⟨hA_max', hres', Q_eps, hQ_in, hres, hgra⟩ :=
    corollary_2_17 hω_pos hω_sum hA hS hε hF
  have hA_eq : A_comb =
      opFromNonexpansive (fun x ↦
        (2 : ℝ) • (∑ i : Fin I, ω i • MonotoneOperator.resolvent (A i) 1 x) - x) :=
    hA_comb.eq_of_resolvent_eq hA_max' one_pos (hJ.trans hres'.symm)
  rw [hA_eq]
  exact ⟨Q_eps, hQ_in, hres, hgra⟩

/-- **Sharpness of nonexpansiveness against unconstrained approximation**: while an unconstrained
$1$-layer linear network using only $\mathrm{Id} \in \mathcal{F}$ represents the $2$-Lipschitz
expansive operator $T(x) = 2x$ with zero error, any network $Q_\varepsilon \in
\mathcal{N}_{\mathcal{F}}(\mathbb{R}, \mathbb{R})$ satisfies $1$-Lipschitzness of $Q_\varepsilon$
and firm nonexpansiveness of $J_{A_\varepsilon} = \frac{\mathrm{Id} + Q_\varepsilon}{2}$, and
neither $Q_\varepsilon$ nor $J_{A_\varepsilon}$ can approximate $T$ within $\varepsilon = 1/4$ on
the closed unit ball. -/
theorem remark_2_18 {F : NeuralNetwork.ActivationDict}
    (hF : NeuralNetwork.IsAllowableActivationDict F) :
    let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (2 : ℝ) • x
    (∃ Q_lin : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin 1)) 1,
      Q_lin.UsesDict F ∧ Q_lin.eval = T) ∧
    (∀ Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin 1)) 1,
      NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps →
        let J_eps := MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1
        IsFirmlyNonexpansive J_eps ∧
          (¬ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
            ‖T x - Q_eps.eval x‖ ≤ 1 / 4) ∧
          (¬ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
            ‖T x - J_eps x‖ ≤ 1 / 4)) := by
  intro T
  refine ⟨?_, ?_⟩
  · let Q_lin : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin 1)) 1 :=
      { hidDim := 1
        inWeight := (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
        inBias := 0
        inAct := id
        mid := .nil 1 }
    refine ⟨Q_lin, ⟨NeuralNetwork.InBlockClosure.of_mem (hF.id_mem 1), trivial⟩, funext fun x ↦ ?_⟩
    simp [Q_lin, NeuralNetwork.EuclidNN.eval_def, T]
  · intro Q_eps hQ_in J_eps
    have hQ_lip : LipschitzWith 1 Q_eps.eval := lipschitzOnWith_univ.mp hQ_in.2.2
    have hJ_firm : IsFirmlyNonexpansive J_eps :=
      (isMaximalMonotone_opFromNonexpansive hQ_lip).isFirmlyNonexpansive_resolvent one_pos
    have hJ_lip : LipschitzWith 1 J_eps := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, J_eps,
        resolvent_opFromNonexpansive hQ_lip]
      have hdiff : (1 / 2 : ℝ) • (x + Q_eps.eval x) - (1 / 2 : ℝ) • (y + Q_eps.eval y) =
          (1 / 2 : ℝ) • ((x - y) + (Q_eps.eval x - Q_eps.eval y)) := by
        rw [← smul_sub]
        congr 1
        abel
      have hQ_xy : ‖Q_eps.eval x - Q_eps.eval y‖ ≤ ‖x - y‖ := by
        simpa [dist_eq_norm] using hQ_lip.dist_le_mul x y
      calc ‖(1 / 2 : ℝ) • (x + Q_eps.eval x) - (1 / 2 : ℝ) • (y + Q_eps.eval y)‖
          = (1 / 2 : ℝ) * ‖(x - y) + (Q_eps.eval x - Q_eps.eval y)‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * (‖x - y‖ + ‖Q_eps.eval x - Q_eps.eval y‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖x - y‖ + ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hQ_xy _) (by norm_num)
        _ = ‖x - y‖ := by ring
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hx₁_norm : ‖x₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x₁]
    have hx₁_mem : x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hx₁_norm]
    have hx₀_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      simp [Metric.mem_closedBall]
    have hT_dist : ‖T x₁ - T 0‖ = 2 := by
      simp only [T, smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        hx₁_norm, mul_one]
    refine ⟨hJ_firm, ?_, ?_⟩
    · intro happrox
      have h1 := happrox x₁ hx₁_mem
      have h0 := happrox 0 hx₀_mem
      have hQ_dist : ‖Q_eps.eval x₁ - Q_eps.eval 0‖ ≤ 1 := by
        have hd := hQ_lip.dist_le_mul x₁ 0
        simpa [dist_eq_norm, hx₁_norm] using hd
      have htri : ‖T x₁ - T 0‖ ≤
          ‖T x₁ - Q_eps.eval x₁‖ + ‖Q_eps.eval x₁ - Q_eps.eval 0‖ +
            ‖Q_eps.eval 0 - T 0‖ := by
        calc ‖T x₁ - T 0‖
            = ‖(T x₁ - Q_eps.eval x₁) + ((Q_eps.eval x₁ - Q_eps.eval 0) +
                (Q_eps.eval 0 - T 0))‖ := by
              congr 1
              abel
          _ ≤ ‖T x₁ - Q_eps.eval x₁‖ +
                ‖(Q_eps.eval x₁ - Q_eps.eval 0) + (Q_eps.eval 0 - T 0)‖ :=
              norm_add_le _ _
          _ ≤ ‖T x₁ - Q_eps.eval x₁‖ +
                (‖Q_eps.eval x₁ - Q_eps.eval 0‖ + ‖Q_eps.eval 0 - T 0‖) :=
              add_le_add_right (norm_add_le _ _) _
          _ = ‖T x₁ - Q_eps.eval x₁‖ + ‖Q_eps.eval x₁ - Q_eps.eval 0‖ +
                ‖Q_eps.eval 0 - T 0‖ := by ring
      rw [norm_sub_rev (Q_eps.eval 0) (T 0)] at htri
      linarith
    · intro happrox
      have h1 := happrox x₁ hx₁_mem
      have h0 := happrox 0 hx₀_mem
      have hJ_dist : ‖J_eps x₁ - J_eps 0‖ ≤ 1 := by
        have hd := hJ_lip.dist_le_mul x₁ 0
        simpa [dist_eq_norm, hx₁_norm] using hd
      have htri : ‖T x₁ - T 0‖ ≤
          ‖T x₁ - J_eps x₁‖ + ‖J_eps x₁ - J_eps 0‖ + ‖J_eps 0 - T 0‖ := by
        calc ‖T x₁ - T 0‖
            = ‖(T x₁ - J_eps x₁) + ((J_eps x₁ - J_eps 0) + (J_eps 0 - T 0))‖ := by
              congr 1
              abel
          _ ≤ ‖T x₁ - J_eps x₁‖ + ‖(J_eps x₁ - J_eps 0) + (J_eps 0 - T 0)‖ :=
              norm_add_le _ _
          _ ≤ ‖T x₁ - J_eps x₁‖ + (‖J_eps x₁ - J_eps 0‖ + ‖J_eps 0 - T 0‖) :=
              add_le_add_right (norm_add_le _ _) _
          _ = ‖T x₁ - J_eps x₁‖ + ‖J_eps x₁ - J_eps 0‖ + ‖J_eps 0 - T 0‖ := by ring
      rw [norm_sub_rev (J_eps 0) (T 0)] at htri
      linarith

end ConvexCombinationsAndSharpness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete $2$-dimensional non-vacuity witness: a non-diagonal orthogonal-conjugate linear
operator $A = U^* B U$ on $\mathbb{R}^2$ (conjugating $B = 0 \times \mathrm{Id}$ by the
$45^\circ$ orthogonal reflection $U$) is a stationary MMO, and universal approximation on the
closed unit ball with $\varepsilon = 1/4$ and `NeuralNetwork.standardSortDict` yields a nontrivial
nonexpansive neural network $Q_\varepsilon \neq 0$ approximating $J_A$ and $\mathrm{gra}(A)$. -/
theorem exists_nontrivial_theorem_2_16_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin 2)) 2),
      IsStationaryMMO (fun _ : Fin 2 ↦ ℝ) A ∧
      (∃ y ∈ A (WithLp.toLp 2 ![0, 1]), y 0 ≠ 0) ∧
      NeuralNetwork.InNNClass NeuralNetwork.standardSortDict Set.univ Set.univ Q_eps ∧
      Q_eps.eval ≠ 0 ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖MonotoneOperator.resolvent A 1 x -
          MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1 x‖ ≤ 1 / 4) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), y ∈ A x →
        x + y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        ∃ x_eps y_eps : EuclideanSpace ℝ (Fin 2),
          y_eps ∈ opFromNonexpansive Q_eps.eval x_eps ∧
            ‖x - x_eps‖ ≤ 1 / 4 ∧ ‖y - y_eps‖ ≤ 1 / 4) := by
  let r : ℝ := 1 / Real.sqrt 2
  have hr_sq : r ^ 2 = 1 / 2 := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![r * (x 0 + x 1), r * (x 0 - x 1)]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const.mul
            (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).add
              ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))
        · exact continuous_const.mul
            (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).sub
              ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))) }
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    piLpProdOp ![fun _ : ℝ ↦ ({0} : Set ℝ), fun t : ℝ ↦ ({t} : Set ℝ)]
  let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun x ↦ U '' B (U x)
  have hA_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      A x = {WithLp.toLp 2 ![(1 / 2 : ℝ) * (x 0 - x 1), -(1 / 2 : ℝ) * (x 0 - x 1)]} :=
    fun x ↦ by
      ext y
      dsimp only [A, B]
      rw [Set.mem_image]
      simp_rw [mem_piLpProdOp_iff]
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
        ext i
        fin_cases i
        · simp only [U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz0, hz1, zero_add]
          calc r * (r * (x 0 - x 1))
              = r ^ 2 * (x 0 - x 1) := by ring
            _ = (1 / 2 : ℝ) * (x 0 - x 1) := by rw [hr_sq]
        · simp only [U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz0, hz1, zero_sub,
            mul_neg]
          calc -(r * (r * (x 0 - x 1)))
              = -(r ^ 2 * (x 0 - x 1)) := by ring
            _ = -(1 / 2 : ℝ) * (x 0 - x 1) := by rw [hr_sq]; ring
      · rintro rfl
        refine ⟨WithLp.toLp 2 ![0, (U x) 1], ⟨rfl, rfl⟩, ?_⟩
        ext i
        fin_cases i
        · simp only [U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
          calc r * (r * (x 0 - x 1))
              = r ^ 2 * (x 0 - x 1) := by ring
            _ = (1 / 2 : ℝ) * (x 0 - x 1) := by rw [hr_sq]
        · simp only [U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, mul_neg]
          calc -(r * (r * (x 0 - x 1)))
              = -(r ^ 2 * (x 0 - x 1)) := by ring
            _ = -(1 / 2 : ℝ) * (x 0 - x 1) := by rw [hr_sq]; ring
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦
    { toFun := fun x ↦ (U x) k
      map_add' := fun x y ↦ by rw [map_add, PiLp.add_apply]
      map_smul' := fun c x ↦ by
        rw [map_smul, PiLp.smul_apply]
        rfl
      cont := ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp U.continuous }
  have hP_id : ∑ k : Fin 2, (P k).adjoint.comp (P k) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext x i
    rw [Fin.sum_univ_two]
    have hadj : ∀ (k : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
        (P k).adjoint (P k z) = WithLp.toLp 2 ![P k z * (U (WithLp.toLp 2 ![1, 0])) k,
          P k z * (U (WithLp.toLp 2 ![0, 1])) k] := fun k z ↦ by
      refine ext_inner_left ℝ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases k <;> simp [P, U, RCLike.inner_apply, conj_trivial] <;> ring
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      hadj 0 x, hadj 1 x]
    fin_cases i
    · simp only [PiLp.add_apply, P, U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc r * (x 0 + x 1) * (r * (1 + 0)) + r * (x 0 - x 1) * (r * (1 - 0))
          = r ^ 2 * (2 * x 0) := by ring
        _ = x 0 := by rw [hr_sq]; ring
    · simp only [PiLp.add_apply, P, U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc r * (x 0 + x 1) * (r * (0 + 1)) + r * (x 0 - x 1) * (r * (0 - 1))
          = r ^ 2 * (2 * x 1) := by ring
        _ = x 1 := by rw [hr_sq]; ring
  have hsurj : ∀ y : EuclideanSpace ℝ (Fin 2), ∃ x : EuclideanSpace ℝ (Fin 2), y - x ∈ A x :=
    fun y ↦ by
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
        ![y 0 - (1 / 4 : ℝ) * (y 0 - y 1), y 1 + (1 / 4 : ℝ) * (y 0 - y 1)]
      refine ⟨x, ?_⟩
      rw [hA_eq x, Set.mem_singleton_iff]
      ext i
      fin_cases i <;> simp [x, PiLp.sub_apply] <;> ring
  have hmonk : ∀ (k : Fin 2) (p q p' q' : EuclideanSpace ℝ (Fin 2)),
      p' ∈ A p → q' ∈ A q → 0 ≤ ⟪P k (p - q), P k (p' - q')⟫_ℝ := by
    intro k p q p' q' hp' hq'
    rw [hA_eq p, Set.mem_singleton_iff] at hp'
    rw [hA_eq q, Set.mem_singleton_iff] at hq'
    subst hp' hq'
    rcases k with ⟨_ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      rw [hk0]
      have h0 : P 0
          (WithLp.toLp 2 ![(1 / 2 : ℝ) * (p 0 - p 1), -(1 / 2 : ℝ) * (p 0 - p 1)] -
            WithLp.toLp 2 ![(1 / 2 : ℝ) * (q 0 - q 1), -(1 / 2 : ℝ) * (q 0 - q 1)]) = 0 := by
        simp only [P, U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h0, inner_zero_right]
    · have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      rw [hk1]
      have h1 : P 1
          (WithLp.toLp 2 ![(1 / 2 : ℝ) * (p 0 - p 1), -(1 / 2 : ℝ) * (p 0 - p 1)] -
            WithLp.toLp 2 ![(1 / 2 : ℝ) * (q 0 - q 1), -(1 / 2 : ℝ) * (q 0 - q 1)]) =
          P 1 (p - q) := by
        simp only [P, U, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h1, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    · omega
  have hA_stat : IsStationaryMMO (fun _ : Fin 2 ↦ ℝ) A :=
    isStationaryMMO_of_resolvent_range P hP_id hsurj hmonk
  have hnondiag : ∃ y ∈ A (WithLp.toLp 2 ![0, 1]), y 0 ≠ 0 := by
    refine ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), 1 / 2], ?_, ?_⟩
    · rw [hA_eq, Set.mem_singleton_iff]
      ext i
      fin_cases i <;> simp
    · simp
  obtain ⟨Q_eps, hQ_in, hres, hgra⟩ :=
    theorem_2_16 hA_stat (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (by norm_num : (0 : ℝ) < 1 / 4) NeuralNetwork.isAllowableActivationDict_standardSortDict
  have hQ_ne : Q_eps.eval ≠ 0 := by
    intro hzero
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hx₀_norm : ‖x₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x₀]
    have hx₀_mem : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hx₀_norm]
    have hJA_x₀ : MonotoneOperator.resolvent A 1 x₀ = WithLp.toLp 2 ![3 / 4, 1 / 4] := by
      symm
      refine (hA_stat.isMaximalMonotone.eq_resolvent_iff one_pos).mpr
        ⟨WithLp.toLp 2 ![1 / 4, -(1 / 4 : ℝ)], ?_, ?_⟩
      · rw [hA_eq, Set.mem_singleton_iff]
        ext i
        fin_cases i <;> (simp; norm_num)
      · ext i
        fin_cases i <;> simp [x₀]
        norm_num
    have hQ_lip : LipschitzWith 1 Q_eps.eval := lipschitzOnWith_univ.mp hQ_in.2.2
    have hJAeps_x₀ :
        MonotoneOperator.resolvent (opFromNonexpansive Q_eps.eval) 1 x₀ =
          WithLp.toLp 2 ![1 / 2, 0] := by
      rw [resolvent_opFromNonexpansive hQ_lip, hzero]
      ext i
      fin_cases i <;> simp [x₀]
    have hbound := hres x₀ hx₀_mem
    rw [hJA_x₀, hJAeps_x₀] at hbound
    have hnorm_sq : ‖WithLp.toLp 2 ![3 / 4, 1 / 4] -
        (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 8 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      norm_num
    have hle_sq : ‖WithLp.toLp 2 ![3 / 4, 1 / 4] -
        (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    linarith
  exact ⟨A, Q_eps, hA_stat, hnondiag, hQ_in, hQ_ne, hres, hgra⟩

/-- **Sharpness witness on Euclidean space**: the $2$-Lipschitz operator $x \mapsto 2x$ on
$\mathbb{R}^1$ cannot be approximated within $\varepsilon = 1/4$ on the closed unit ball
$\overline{B}(0, 1)$ by any $1$-Lipschitz neural network $Q_\varepsilon \in
\mathcal{N}_{\mathcal{F}}(\mathbb{R}^1, \mathbb{R}^1)$. -/
theorem not_approx_nonexpansive_of_expansive (F : NeuralNetwork.ActivationDict) :
    ¬ ∃ Q_eps : NeuralNetwork.EuclidNN (EuclideanSpace ℝ (Fin 1)) 1,
      NeuralNetwork.InNNClass F Set.univ Set.univ Q_eps ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ‖(2 : ℝ) • x - Q_eps.eval x‖ ≤ 1 / 4 := by
  rintro ⟨Q_eps, hQ_in, happrox⟩
  have hQ_lip : LipschitzWith 1 Q_eps.eval := lipschitzOnWith_univ.mp hQ_in.2.2
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₁]
  have hx₁_mem : x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, hx₁_norm]
  have hx₀_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [Metric.mem_closedBall]
  have h1 := happrox x₁ hx₁_mem
  have h0 : ‖Q_eps.eval 0‖ ≤ 1 / 4 := by
    have h0' := happrox 0 hx₀_mem
    simpa [norm_neg] using h0'
  have hQ_dist : ‖Q_eps.eval x₁ - Q_eps.eval 0‖ ≤ 1 := by
    have hd := hQ_lip.dist_le_mul x₁ 0
    simpa [dist_eq_norm, hx₁_norm] using hd
  have h2x₁ : ‖(2 : ℝ) • x₁‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx₁_norm, mul_one]
  have htri : ‖(2 : ℝ) • x₁‖ ≤
      ‖(2 : ℝ) • x₁ - Q_eps.eval x₁‖ + ‖Q_eps.eval x₁ - Q_eps.eval 0‖ + ‖Q_eps.eval 0‖ := by
    calc ‖(2 : ℝ) • x₁‖
        = ‖((2 : ℝ) • x₁ - Q_eps.eval x₁) +
            ((Q_eps.eval x₁ - Q_eps.eval 0) + Q_eps.eval 0)‖ := by
          congr 1
          abel
      _ ≤ ‖(2 : ℝ) • x₁ - Q_eps.eval x₁‖ +
            ‖(Q_eps.eval x₁ - Q_eps.eval 0) + Q_eps.eval 0‖ := norm_add_le _ _
      _ ≤ ‖(2 : ℝ) • x₁ - Q_eps.eval x₁‖ +
            (‖Q_eps.eval x₁ - Q_eps.eval 0‖ + ‖Q_eps.eval 0‖) :=
          add_le_add_right (norm_add_le _ _) _
      _ = ‖(2 : ℝ) • x₁ - Q_eps.eval x₁‖ + ‖Q_eps.eval x₁ - Q_eps.eval 0‖ + ‖Q_eps.eval 0‖ := by
          ring
  linarith

/-- **Scalar sharpness witness on $\mathbb{R}$**: the $2$-Lipschitz map $x \mapsto 2x$ on
$\mathbb{R}$ cannot be approximated within $\varepsilon = 1/4$ on `Metric.closedBall (0 : ℝ) 1` by
any $1$-Lipschitz scalar neural network $Q_\varepsilon \in
\mathcal{N}_{\mathcal{F}}(\mathbb{R}, \mathbb{R})$. -/
theorem not_approx_nonexpansive_of_expansive_scalar (F : NeuralNetwork.ActivationDict) :
    ¬ ∃ Q_eps : NeuralNetwork.EuclidNN ℝ 1,
      NeuralNetwork.InScalarNNClass F ℝ Q_eps ∧
        ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
          ‖(2 : ℝ) • x - Q_eps.evalScalar x‖ ≤ 1 / 4 := by
  rintro ⟨Q_eps, hQ_in, happrox⟩
  have h1 : |2 - Q_eps.evalScalar 1| ≤ 1 / 4 := by
    simpa [Real.norm_eq_abs] using happrox 1 (by simp [Metric.mem_closedBall])
  have h0 : |Q_eps.evalScalar 0| ≤ 1 / 4 := by
    simpa [Real.norm_eq_abs, abs_neg] using happrox 0 (by simp [Metric.mem_closedBall])
  have hlip : |Q_eps.evalScalar 1 - Q_eps.evalScalar 0| ≤ 1 := by
    simpa [Real.dist_eq] using hQ_in.2.dist_le_mul 1 0
  have habs : (2 : ℝ) ≤
      |2 - Q_eps.evalScalar 1| + |Q_eps.evalScalar 1 - Q_eps.evalScalar 0| + |Q_eps.evalScalar 0| :=
    calc (2 : ℝ)
        = |(2 - Q_eps.evalScalar 1) + ((Q_eps.evalScalar 1 - Q_eps.evalScalar 0) +
            Q_eps.evalScalar 0)| := by
          norm_num
      _ ≤ |2 - Q_eps.evalScalar 1| +
            |(Q_eps.evalScalar 1 - Q_eps.evalScalar 0) + Q_eps.evalScalar 0| := abs_add_le _ _
      _ ≤ |2 - Q_eps.evalScalar 1| +
            (|Q_eps.evalScalar 1 - Q_eps.evalScalar 0| + |Q_eps.evalScalar 0|) :=
          add_le_add_right (abs_add_le _ _) _
      _ = |2 - Q_eps.evalScalar 1| + |Q_eps.evalScalar 1 - Q_eps.evalScalar 0| +
            |Q_eps.evalScalar 0| := by ring
  linarith

end Witnesses

end Papers.arxiv_2012_13247
