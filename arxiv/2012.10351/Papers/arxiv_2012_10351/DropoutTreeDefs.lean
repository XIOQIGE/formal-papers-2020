module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.ProbHelpers
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.UniformSpace.Compact

/-!
# Filtered Base Networks, Inductive Radii, and Dropout-Trees

Formalization of the global base-network setup, inductive layerwise radius bounds `R_0, ..., R_L`,
dropout-trees on `SimpleGraph.IsTree`, rescaled edge weights `V^e := W^e ÷ E[F^e]`, recursive
stochastic and deterministic tree evaluations, and the property `ApProp`
(`\propprob_\Gamma(\delta, \epsilon)`).

## Main declarations

* `FilteredBaseNet`, `ValidRadii`, `constructRadii`, `validRadii_constructRadii`,
  `baseEvalPrefix`, `est_transfer_Rjs`: global base network parameters and inductive radius bounds.
* `DropoutTree`, `DropoutTree.IsFull`, `DropoutTree.AllEdgesIndep`: finite rooted trees on
  `SimpleGraph.IsTree` with bounded depth and i.i.d. `{0, 1}`-valued random filter matrices.
* `V_rescaled`, `phiVertex`, `phiVertexDet`, `phiGammaRoot`, `phiGammaDetRoot`, `inGamma`,
  `phiVertexDet_inGamma_eq_eval`, `apSup`, `ApProp`: stochastic and deterministic tree evaluations,
  leaf transfer map, and `ApProp`.
* `trivialTree`, `trivialTree_allEdgesIndep`, `trivialTree_apProp`: single-vertex dropout-tree base
  case.

## Source correspondence

* `UADNNs.tex` (`arXiv:2012.10351v1`): Sec 4.1–4.2 & App B.2.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2012_10351

/-! ### Dimension Casts and Measurability of Compact Suprema -/

section CastHelpers

variable {m n p m₁ m₂ n₁ n₂ : ℕ}

/-- Re-index a Euclidean vector along a propositional equality of dimensions `m = n`. -/
noncomputable def castEuclid (h : m = n) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (Fin.cast h.symm i))

@[simp]
theorem castEuclid_apply (h : m = n) (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (castEuclid h x).ofLp i = x.ofLp (Fin.cast h.symm i) := rfl

@[simp]
theorem castEuclid_rfl (h : m = m) (x : EuclideanSpace ℝ (Fin m)) :
    castEuclid h x = x := by
  ext i; rfl

theorem castEuclid_trans (h₁ : m = n) (h₂ : n = p) (x : EuclideanSpace ℝ (Fin m)) :
    castEuclid h₂ (castEuclid h₁ x) = castEuclid (h₁.trans h₂) x := by
  ext i; rfl

theorem castEuclid_add (h : m = n) (x y : EuclideanSpace ℝ (Fin m)) :
    castEuclid h (x + y) = castEuclid h x + castEuclid h y := by
  ext i; rfl

theorem castEuclid_smul (h : m = n) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    castEuclid h (c • x) = c • castEuclid h x := by
  ext i; rfl

theorem castEuclid_finset_sum {ι : Type*} (s : Finset ι) (h : m = n)
    (f : ι → EuclideanSpace ℝ (Fin m)) :
    castEuclid h (∑ i ∈ s, f i) = ∑ i ∈ s, castEuclid h (f i) := by
  subst h; simp

theorem castEuclid_applyActivation (h : m = n) (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    castEuclid h (applyActivation σ x) = applyActivation σ (castEuclid h x) := by
  ext i; rfl

@[simp]
theorem dist_castEuclid (h : m = n) (x y : EuclideanSpace ℝ (Fin m)) :
    dist (castEuclid h x) (castEuclid h y) = dist x y := by
  subst h; simp

@[simp]
theorem norm_castEuclid (h : m = n) (x : EuclideanSpace ℝ (Fin m)) :
    ‖castEuclid h x‖ = ‖x‖ := by
  subst h; simp

theorem continuous_castEuclid (h : m = n) : Continuous (castEuclid h) := by
  subst h
  convert continuous_id using 1
  ext x; simp

/-- Re-index a real matrix along propositional equalities of dimensions. -/
def castMatrix (hm : m₁ = m₂) (hn : n₁ = n₂) (A : Matrix (Fin m₁) (Fin n₁) ℝ) :
    Matrix (Fin m₂) (Fin n₂) ℝ :=
  Matrix.of fun r c ↦ A (Fin.cast hm.symm r) (Fin.cast hn.symm c)

@[simp]
theorem castMatrix_apply (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (r : Fin m₂) (c : Fin n₂) :
    castMatrix hm hn A r c = A (Fin.cast hm.symm r) (Fin.cast hn.symm c) := rfl

@[simp]
theorem castMatrix_rfl (hm : m = m) (hn : n = n) (A : Matrix (Fin m) (Fin n) ℝ) :
    castMatrix hm hn A = A := by
  ext r c; rfl

theorem castMatrix_cancel (hm : m₁ = m₂) (hn : n₁ = n₂) (A : Matrix (Fin m₁) (Fin n₁) ℝ) :
    castMatrix hm.symm hn.symm (castMatrix hm hn A) = A := by
  ext r c; rfl

theorem castEuclid_matVecMul (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (x : EuclideanSpace ℝ (Fin n₁)) :
    castEuclid hm (matVecMul A x) = matVecMul (castMatrix hm hn A) (castEuclid hn x) := by
  subst hm hn; simp

theorem castMatrix_hadamard (hm : m₁ = m₂) (hn : n₁ = n₂) (A B : Matrix (Fin m₁) (Fin n₁) ℝ) :
    castMatrix hm hn (A ⊙ B) = castMatrix hm hn A ⊙ castMatrix hm hn B := by
  ext r c; rfl

theorem castMatrix_matDiv (hm : m₁ = m₂) (hn : n₁ = n₂) (A B : Matrix (Fin m₁) (Fin n₁) ℝ) :
    castMatrix hm hn (matDiv A B) = matDiv (castMatrix hm hn A) (castMatrix hm hn B) := by
  ext r c; rfl

theorem continuous_castMatrix (hm : m₁ = m₂) (hn : n₁ = n₂) : Continuous (castMatrix hm hn) := by
  subst hm hn
  convert continuous_id using 1
  ext A; simp

/-- Cast a Euclidean vector across equal layer indices `Fin (net.L + 1)`. -/
noncomputable abbrev castDimVec {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ : Fin (net.L + 1)}
    (hj : j₁ = j₂) (x : EuclideanSpace ℝ (Fin (net.dims j₁))) :
    EuclideanSpace ℝ (Fin (net.dims j₂)) :=
  castEuclid (congrArg net.dims hj) x

/-- Cast a layer matrix across equal layer indices `Fin net.L`. -/
abbrev castDimMat {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ : Fin net.L} (hj : j₁ = j₂)
    (A : Matrix (Fin (net.dims j₁.succ)) (Fin (net.dims j₁.castSucc)) ℝ) :
    Matrix (Fin (net.dims j₂.succ)) (Fin (net.dims j₂.castSucc)) ℝ :=
  castMatrix (congrArg (net.dims ·.succ) hj) (congrArg (net.dims ·.castSucc) hj) A

theorem continuous_castDimVec {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ : Fin (net.L + 1)}
    (h : j₁ = j₂) : Continuous (castDimVec h) :=
  continuous_castEuclid (congrArg net.dims h)

theorem castDimVec_rfl {d : ℕ} {net : FeedforwardNet d} {j : Fin (net.L + 1)} (h : j = j)
    (x : EuclideanSpace ℝ (Fin (net.dims j))) : castDimVec h x = x :=
  castEuclid_rfl _ x

theorem castDimVec_trans {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ j₃ : Fin (net.L + 1)}
    (h₁ : j₁ = j₂) (h₂ : j₂ = j₃) (x : EuclideanSpace ℝ (Fin (net.dims j₁))) :
    castDimVec h₂ (castDimVec h₁ x) = castDimVec (h₁.trans h₂) x := by
  subst h₁ h₂; simp

theorem castDimVec_finset_sum {ι : Type*} (s : Finset ι) {d : ℕ} {net : FeedforwardNet d}
    {j₁ j₂ : Fin (net.L + 1)} (hj : j₁ = j₂) (f : ι → EuclideanSpace ℝ (Fin (net.dims j₁))) :
    castDimVec hj (∑ i ∈ s, f i) = ∑ i ∈ s, castDimVec hj (f i) := by
  subst hj; simp

theorem castDimVec_matVecMul' {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ : Fin net.L}
    {j₃ : Fin (net.L + 1)} (hj : j₁ = j₂) (hc : j₃ = j₁.castSucc)
    (A : Matrix (Fin (net.dims j₁.succ)) (Fin (net.dims j₁.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (net.dims j₃))) :
    matVecMul (castDimMat hj A) (castDimVec (hc.trans (congrArg Fin.castSucc hj)) x) =
      castDimVec (congrArg Fin.succ hj) (matVecMul A (castDimVec hc x)) := by
  subst hj; simp

theorem castDimMat_hadamard {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ : Fin net.L}
    (hj : j₁ = j₂) (A B : Matrix (Fin (net.dims j₁.succ)) (Fin (net.dims j₁.castSucc)) ℝ) :
    castDimMat hj (A ⊙ B) = castDimMat hj A ⊙ castDimMat hj B := by
  ext r c; rfl

theorem castDimMat_matDiv {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ : Fin net.L}
    (hj : j₁ = j₂) (A B : Matrix (Fin (net.dims j₁.succ)) (Fin (net.dims j₁.castSucc)) ℝ) :
    castDimMat hj (matDiv A B) = matDiv (castDimMat hj A) (castDimMat hj B) := by
  ext r c; rfl

theorem castDimMat_cancel {d : ℕ} {net : FeedforwardNet d} {j₁ j₂ : Fin net.L}
    (hj : j₁ = j₂) (A : Matrix (Fin (net.dims j₁.succ)) (Fin (net.dims j₁.castSucc)) ℝ) :
    castDimMat hj.symm (castDimMat hj A) = A := by
  ext r c; rfl

theorem continuous_sum_finset {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem measurable_sSup_compact_of_continuous {Ω α : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [SecondCountableTopology α] {K : Set α} (hK : IsCompact K)
    {f : Ω → α → ℝ} (hf_meas : ∀ a ∈ K, Measurable (fun ω ↦ f ω a))
    (hf_cont : ∀ ω, ContinuousOn (f ω) K) : Measurable (fun ω ↦ sSup ((f ω) '' K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [measurable_const]
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hKne.to_subtype
    obtain ⟨Dsub, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
    let D : Set α := Subtype.val '' Dsub
    have hDK : D ⊆ K := Subtype.coe_image_subset K Dsub
    have hDne : D.Nonempty := hD_dense.nonempty.image Subtype.val
    have hsSup_eq : ∀ ω, sSup ((f ω) '' K) = sSup ((f ω) '' D) := fun ω ↦ by
      have hKbdd := (hK.image_of_continuousOn (hf_cont ω)).bddAbove
      refine le_antisymm (csSup_le (hKne.image _) ?_)
        (csSup_le_csSup hKbdd (hDne.image _) (Set.image_mono hDK))
      rintro _ ⟨x, hxK, rfl⟩
      have hcl := closure_minimal (fun y hyD ↦ le_csSup (hKbdd.mono (Set.image_mono hDK))
          ⟨y.1, ⟨y, hyD, rfl⟩, rfl⟩)
        (isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp (hf_cont ω)))
      rw [hD_dense.closure_eq] at hcl
      exact hcl (Set.mem_univ ⟨x, hxK⟩)
    refine measurable_of_Ioi fun r ↦ ?_
    have hpre : (fun ω ↦ sSup ((f ω) '' K)) ⁻¹' Set.Ioi r = ⋃ d ∈ D, {ω | r < f ω d} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, hsSup_eq ω, Set.mem_iUnion, Set.mem_ofPred_eq]
      rw [lt_csSup_iff (((hK.image_of_continuousOn (hf_cont ω)).bddAbove).mono
        (Set.image_mono hDK)) (hDne.image _)]
      exact ⟨by rintro ⟨_, ⟨d, hd, rfl⟩, hrd⟩; exact ⟨d, hd, hrd⟩,
        by rintro ⟨d, hd, hrd⟩; exact ⟨f ω d, ⟨d, hd, rfl⟩, hrd⟩⟩
    rw [hpre]
    exact MeasurableSet.biUnion (hD_count.image Subtype.val) fun d hd ↦
      measurableSet_lt measurable_const (hf_meas d (hDK hd))

theorem isCompact_closedBall_prod_graph {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {R δ : ℝ} {g : E → F} (hg : Continuous g) :
    IsCompact {p : E × F | p.1 ∈ Metric.closedBall 0 R ∧ p.2 ∈ Metric.closedBall (g p.1) δ} := by
  have hK1 : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨C, hC⟩ := hK1.exists_bound_of_continuousOn hg.continuousOn
  refine (hK1.prod (isCompact_closedBall (0 : F) (C + max δ 0))).of_isClosed_subset
    ((isClosed_le ((continuous_dist (α := E)).comp (continuous_fst.prodMk continuous_const))
        continuous_const).inter (isClosed_le ((continuous_dist (α := F)).comp
        (continuous_snd.prodMk (hg.comp continuous_fst))) continuous_const))
    fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ⟨hx, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy' : ‖y - g x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  calc ‖y‖ = ‖(y - g x) + g x‖ := by abel_nf
    _ ≤ ‖y - g x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ C + max δ 0 := by linarith [hy'.trans (le_max_left δ 0), hC x hx]

end CastHelpers

/-! ### Filtered Base Network Setup and Inductive Radii -/

section BaseNet

/-- Fixed global parameters for the expectation-replacement dropout construction (`UADNNs.tex:685`):
base network `net`, input ball radius `R > 0`, filter success lower bound `β ∈ (0, 1)`, margin
`Q > 1`, and integrability exponent `q ≥ 1`. -/
structure FilteredBaseNet (d : ℕ) where
  /-- Fixed base feedforward neural network `Ψ`. -/
  net : FeedforwardNet d
  /-- Input ball radius `R > 0`. -/
  R : ℝ
  /-- Positivity of `R`. -/
  hR : 0 < R
  /-- Lower bound `β` on `P[F_{rc} = 1]`. -/
  β : ℝ
  /-- Positivity of `β`. -/
  hβ_pos : 0 < β
  /-- Strict upper bound `β < 1`. -/
  hβ_lt : β < 1
  /-- Scaling margin `Q > 1`. -/
  Q : ℝ
  /-- Strict bound `1 < Q`. -/
  hQ : 1 < Q
  /-- Integrability exponent `q ≥ 1`. -/
  q : ℝ
  /-- Lower bound `1 ≤ q`. -/
  hq : 1 ≤ q

variable {d : ℕ}

/-- Inductive radius specification `R_0, ..., R_L` ensuring layerwise boundedness across all
filter realizations and averaged subnetworks (`eq:definition_R_j`). -/
def ValidRadii (ctx : FilteredBaseNet d) (R_seq : Fin (ctx.net.L + 1) → ℝ) : Prop :=
  R_seq 0 = ctx.Q / ctx.β * ctx.R + 1 ∧
    ∀ (j : Fin ctx.net.L) (x : EuclideanSpace ℝ (Fin (ctx.net.dims j.succ))),
      ‖x‖ < ctx.β⁻¹ * ‖ctx.net.W j‖ * R_seq j.castSucc + 1 →
      ‖applyActivation (ctx.net.σ j) (x + ctx.net.b j)‖ < R_seq j.succ - 1

theorem ValidRadii.one_lt {ctx : FilteredBaseNet d} {R_seq : Fin (ctx.net.L + 1) → ℝ}
    (hR : ValidRadii ctx R_seq) : ∀ j : Fin (ctx.net.L + 1), 1 < R_seq j := by
  have hnat : ∀ (k : ℕ) (hk : k < ctx.net.L + 1), 1 < R_seq ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro _
      change 1 < R_seq 0
      rw [hR.1]
      linarith [mul_pos (div_pos (zero_lt_one.trans ctx.hQ) ctx.hβ_pos) ctx.hR]
    | succ k ih =>
      intro hk
      let j : Fin ctx.net.L := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hprev : 1 < R_seq j.castSucc := ih (Nat.lt_trans j.isLt (Nat.lt_succ_self _))
      have hlt := hR.2 j 0 (by
        rw [norm_zero]
        have hnn : 0 ≤ ctx.β⁻¹ * ‖ctx.net.W j‖ * R_seq j.castSucc :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr ctx.hβ_pos.le) (norm_nonneg _))
            (zero_lt_one.trans hprev).le
        linarith)
      change 1 < R_seq j.succ
      linarith [norm_nonneg (applyActivation (ctx.net.σ j) (0 + ctx.net.b j))]
  exact fun j ↦ hnat j.1 j.2

theorem ValidRadii.pos {ctx : FilteredBaseNet d} {R_seq : Fin (ctx.net.L + 1) → ℝ}
    (hR : ValidRadii ctx R_seq) (j : Fin (ctx.net.L + 1)) : 0 < R_seq j :=
  zero_lt_one.trans (hR.one_lt j)

theorem layerActBound_exists (ctx : FilteredBaseNet d) (j : Fin ctx.net.L) (rad : ℝ) :
    ∃ B : ℝ, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (ctx.net.dims j.succ))) rad,
      ‖applyActivation (ctx.net.σ j) (x + ctx.net.b j)‖ ≤ B :=
  (isCompact_closedBall 0 rad).exists_bound_of_continuousOn
    ((continuous_applyActivation (ctx.net.hσ j) _).comp
      (continuous_id.add continuous_const)).continuousOn

/-- Recursive helper defining the inductive radius bound at depth `k : ℕ`. -/
noncomputable def constructRadiiNat (ctx : FilteredBaseNet d) : ℕ → ℝ
  | 0 => ctx.Q / ctx.β * ctx.R + 1
  | k + 1 =>
    if hk : k < ctx.net.L then
      let j : Fin ctx.net.L := ⟨k, hk⟩
      max 0 (Classical.choose (layerActBound_exists ctx j
        (ctx.β⁻¹ * ‖ctx.net.W j‖ * constructRadiiNat ctx k + 1))) + 2
    else 2

/-- Canonical inductive construction of radii `R_0, ..., R_L` satisfying `ValidRadii`. -/
noncomputable def constructRadii (ctx : FilteredBaseNet d) (j : Fin (ctx.net.L + 1)) : ℝ :=
  constructRadiiNat ctx j.1

theorem constructRadii_zero (ctx : FilteredBaseNet d) :
    constructRadii ctx 0 = ctx.Q / ctx.β * ctx.R + 1 := rfl

/-- The constructed sequence `constructRadii ctx` satisfies `ValidRadii ctx`. -/
theorem validRadii_constructRadii (ctx : FilteredBaseNet d) :
    ValidRadii ctx (constructRadii ctx) := by
  refine ⟨rfl, fun j x hx ↦ ?_⟩
  change ‖applyActivation (ctx.net.σ j) (x + ctx.net.b j)‖ < constructRadiiNat ctx (j.1 + 1) - 1
  simp only [constructRadiiNat, j.isLt, ↓reduceDIte]
  linarith [Classical.choose_spec (layerActBound_exists ctx j
    (ctx.β⁻¹ * ‖ctx.net.W j‖ * constructRadiiNat ctx j.1 + 1)) x
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le),
    le_max_right 0 (Classical.choose (layerActBound_exists ctx j
      (ctx.β⁻¹ * ‖ctx.net.W j‖ * constructRadiiNat ctx j.1 + 1)))]

/-- Prefix evaluation of the base neural network `ctx.net` through layer `k ≤ ctx.net.L`. -/
noncomputable def baseEvalPrefix (ctx : FilteredBaseNet d) (k : ℕ) (hk : k ≤ ctx.net.L)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (ctx.net.dims ⟨k, Nat.lt_succ_of_le hk⟩)) :=
  ctx.net.evalPrefix k hk x

/-- Prefix evaluations of `ctx.net` on `closedBall 0 ctx.R` lie strictly inside the open ball of
radius `R_k - 1` for every `k ≤ ctx.net.L` (`est:transfer-Rjs`). -/
theorem est_transfer_Rjs {ctx : FilteredBaseNet d} {R_seq : Fin (ctx.net.L + 1) → ℝ}
    (hR : ValidRadii ctx R_seq) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ctx.R) :
    ∀ (k : ℕ) (hk : k ≤ ctx.net.L),
      ‖baseEvalPrefix ctx k hk x‖ < R_seq ⟨k, Nat.lt_succ_of_le hk⟩ - 1
  | 0, _ => by
    have hx_le : ‖x‖ ≤ ctx.R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h0_eq : ‖baseEvalPrefix ctx 0 (Nat.zero_le _) x‖ = ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [baseEvalPrefix, FeedforwardNet.evalPrefix_zero, WithLp.ofLp_toLp]
      exact Finset.sum_bij (fun i _ ↦ Fin.cast ctx.net.h_in i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
        (fun b _ ↦ ⟨Fin.cast ctx.net.h_in.symm b, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    have hR0 : R_seq ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ = ctx.Q / ctx.β * ctx.R + 1 := hR.1
    linarith [lt_mul_of_one_lt_left ctx.hR ((one_lt_div ctx.hβ_pos).mpr (ctx.hβ_lt.trans ctx.hQ))]
  | k + 1, hk => by
    let j : Fin ctx.net.L := ⟨k, hk⟩
    let y := baseEvalPrefix ctx k (Nat.le_of_succ_le hk) x
    have ih : ‖y‖ < R_seq j.castSucc - 1 := est_transfer_Rjs hR hx k (Nat.le_of_succ_le hk)
    refine hR.2 j (matVecMul (ctx.net.W j) y) ?_
    linarith [norm_matVecMul_le_frobenius (ctx.net.W j) y,
      mul_le_mul_of_nonneg_left (show ‖y‖ ≤ R_seq j.castSucc by linarith)
        (norm_nonneg (ctx.net.W j)),
      le_mul_of_one_le_left (mul_nonneg (norm_nonneg (ctx.net.W j)) (hR.pos j.castSucc).le)
        (one_le_inv₀ ctx.hβ_pos |>.mpr ctx.hβ_lt.le),
      mul_assoc ctx.β⁻¹ ‖ctx.net.W j‖ (R_seq j.castSucc)]

end BaseNet

/-! ### Dropout-Trees on `SimpleGraph.IsTree` -/

section DropoutTreeDef

/-- Level `L - dist v root` of a vertex `v` in a rooted tree, aligning `root` with layer `L`. -/
noncomputable def treeLevel (L : ℕ) {V : Type*} (G : SimpleGraph V) (root v : V) : ℕ :=
  L - G.dist v root

theorem treeLevel_def (L : ℕ) {V : Type*} (G : SimpleGraph V) (root v : V) :
    treeLevel L G root v = L - G.dist v root := rfl

/-- Layer index `⟨level v - 1, _⟩ : Fin L` associated to a vertex `v` of depth `≤ L - 1`. -/
noncomputable def treeNodeLayerFin (L : ℕ) (hL : 0 < L) {V : Type*} {G : SimpleGraph V} {root : V}
    (hdepth : ∀ v, G.dist v root ≤ L - 1) (v : V) : Fin L :=
  ⟨treeLevel L G root v - 1, by
    have := hdepth v
    dsimp [treeLevel]
    omega⟩

theorem treeNodeLayerFin_val (L : ℕ) (hL : 0 < L) {V : Type*} {G : SimpleGraph V} {root : V}
    (hdepth : ∀ v, G.dist v root ≤ L - 1) (v : V) :
    (treeNodeLayerFin L hL hdepth v).1 = L - G.dist v root - 1 := rfl

/-- A dropout-tree `Γ` over `ctx : FilteredBaseNet d` built on a finite tree `(V, graph, isTree)`
with root `root`, depth `≤ ctx.net.L - 1`, and random `{0, 1}`-valued filter matrices `F` on
incoming child edges, i.i.d. at each non-leaf vertex. -/
structure DropoutTree {d : ℕ} (ctx : FilteredBaseNet d) where
  /-- Finite vertex type. -/
  V : Type
  /-- Fintype instance on `V`. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on `V`. -/
  [decEqV : DecidableEq V]
  /-- Underlying undirected tree graph. -/
  graph : SimpleGraph V
  /-- Tree property. -/
  isTree : graph.IsTree
  /-- Distinguished root vertex at level `ctx.net.L`. -/
  root : V
  /-- Tree depth relative to `root` is at most `ctx.net.L - 1`. -/
  depth_le : ∀ v : V, graph.dist v root ≤ ctx.net.L - 1
  /-- Ambient probability space `Ω`. -/
  Ω : Type
  /-- Measurable space on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- Probability measure instance. -/
  [hP : IsProbabilityMeasure P]
  /-- Random filter matrix `F^{(u,v)}` for every incoming child edge `u → v`. -/
  F : (v u : V) → graph.Adj u v ∧ graph.dist v root + 1 = graph.dist u root → Ω →
    Matrix (Fin (ctx.net.dims (treeNodeLayerFin ctx.net.L ctx.net.hL depth_le v).succ))
      (Fin (ctx.net.dims (treeNodeLayerFin ctx.net.L ctx.net.hL depth_le v).castSucc)) ℝ
  /-- Measurability of every edge filter matrix. -/
  F_meas : ∀ v u h, Measurable (F v u h)
  /-- Every filter matrix entry takes values in `{0, 1}`. -/
  F_binary : ∀ v u h ω r c, F v u h ω r c = 0 ∨ F v u h ω r c = 1
  /-- Lower bound `P[F^e_{rc} = 1] ≥ β`. -/
  F_prob_ge : ∀ v u h r c, ctx.β ≤ P.real {ω | F v u h ω r c = 1}
  /-- Mutual independence of filter matrices incoming to any vertex `v`. -/
  children_indep : ∀ v : V,
    iIndepFun (fun u : {u : V // graph.Adj u v ∧ graph.dist v root + 1 = graph.dist u root} ↦
      F v u.1 u.2) P
  /-- Identical distribution among incoming filter matrices at any vertex `v`. -/
  children_ident : ∀ v (u₁ u₂ : V)
    (h₁ : graph.Adj u₁ v ∧ graph.dist v root + 1 = graph.dist u₁ root)
    (h₂ : graph.Adj u₂ v ∧ graph.dist v root + 1 = graph.dist u₂ root),
    IdentDistrib (F v u₁ h₁) (F v u₂ h₂) P P

scoped[Papers.arxiv_2012_10351] attribute [instance] DropoutTree.fintypeV DropoutTree.decEqV
scoped[Papers.arxiv_2012_10351] attribute [instance] DropoutTree.mΩ DropoutTree.hP

namespace DropoutTree

variable {d : ℕ} {ctx : FilteredBaseNet d} (Γ : DropoutTree ctx)

/-- Level `ctx.net.L - dist v root` of a vertex `v` in `Γ`. -/
noncomputable def level (v : Γ.V) : ℕ := treeLevel ctx.net.L Γ.graph Γ.root v

theorem level_def (v : Γ.V) : Γ.level v = ctx.net.L - Γ.graph.dist v Γ.root := rfl

theorem one_le_level (v : Γ.V) : 1 ≤ Γ.level v := by
  have := Γ.depth_le v
  have := ctx.net.hL
  dsimp [level, treeLevel]
  omega

theorem level_le (v : Γ.V) : Γ.level v ≤ ctx.net.L := Nat.sub_le _ _

@[simp]
theorem level_root : Γ.level Γ.root = ctx.net.L := by simp [level, treeLevel]

/-- Level of vertex `v` as an index in `Fin (ctx.net.L + 1)`. -/
noncomputable def levelFin (v : Γ.V) : Fin (ctx.net.L + 1) :=
  ⟨Γ.level v, Nat.lt_succ_of_le (Γ.level_le v)⟩

theorem levelFin_root : Γ.levelFin Γ.root = ⟨ctx.net.L, Nat.lt_succ_self _⟩ := by
  ext; exact Γ.level_root

/-- Layer index `⟨Γ.level v - 1, _⟩ : Fin ctx.net.L` of vertex `v`. -/
noncomputable abbrev nodeLayerFin (v : Γ.V) : Fin ctx.net.L :=
  treeNodeLayerFin ctx.net.L ctx.net.hL Γ.depth_le v

@[simp]
theorem nodeLayerFin_val (v : Γ.V) : (Γ.nodeLayerFin v).1 = Γ.level v - 1 := rfl

theorem nodeLayerFin_succ_eq (v : Γ.V) : (Γ.nodeLayerFin v).succ = Γ.levelFin v := by
  ext
  have := Γ.one_le_level v
  change (Γ.level v - 1) + 1 = Γ.level v
  omega

/-- Finite set of child vertices of `v` in `Γ` (neighbors one step farther from `root`). -/
noncomputable def children (v : Γ.V) : Finset Γ.V :=
  let _ := Classical.decPred
    (fun u : Γ.V ↦ Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)
  Finset.univ.filter
    (fun u : Γ.V ↦ Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)

@[simp]
theorem mem_children {v u : Γ.V} :
    u ∈ Γ.children v ↔ Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root := by
  simp [children]

theorem level_mem_children {v u : Γ.V} (hu : u ∈ Γ.children v) : Γ.level u + 1 = Γ.level v := by
  rw [mem_children] at hu
  have := Γ.depth_le u
  have := ctx.net.hL
  dsimp [level, treeLevel] at *
  omega

theorem level_lt_of_mem_children {v u : Γ.V} (hu : u ∈ Γ.children v) :
    Γ.level u < Γ.level v := by
  have := Γ.level_mem_children hu
  omega

theorem levelFin_eq_castSucc_of_mem_children {v u : Γ.V} (hu : u ∈ Γ.children v) :
    Γ.levelFin u = (Γ.nodeLayerFin v).castSucc := by
  ext
  have := Γ.level_mem_children hu
  change Γ.level u = Γ.level v - 1
  omega

/-- Finite set of leaves of `Γ` (vertices without children). -/
noncomputable def leaves : Finset Γ.V :=
  let _ := Classical.decPred (fun v : Γ.V ↦ Γ.children v = ∅)
  Finset.univ.filter (fun v : Γ.V ↦ Γ.children v = ∅)

@[simp]
theorem mem_leaves {v : Γ.V} : v ∈ Γ.leaves ↔ Γ.children v = ∅ := by simp [leaves]

theorem leaves_nonempty : Γ.leaves.Nonempty := by
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image (Finset.univ : Finset Γ.V) Γ.level
    ⟨Γ.root, Finset.mem_univ _⟩
  exact ⟨v, Γ.mem_leaves.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
    (Γ.level_lt_of_mem_children hu).not_ge (hvmin u (Finset.mem_univ u)))⟩

/-- Every non-root vertex in a finite dropout-tree has a unique parent toward the root. -/
theorem existsUnique_parent {u : Γ.V} (hu : u ≠ Γ.root) : ∃! v : Γ.V, u ∈ Γ.children v := by
  obtain ⟨p, hp_path, hp_len⟩ := Γ.isTree.connected.exists_path_of_dist u Γ.root
  cases p with
  | nil => exact (hu rfl).elim
  | @cons _ v _ hadj q =>
    obtain ⟨q₀, hq₀, hq₀_len⟩ := Γ.isTree.connected.exists_path_of_dist v Γ.root
    have hq_len : q.length = Γ.graph.dist v Γ.root := by
      rw [← hq₀_len, (Γ.isTree.existsUnique_path v Γ.root).unique hp_path.of_cons hq₀]
    refine ⟨v, Γ.mem_children.mpr ⟨hadj, by simpa [hq_len] using hp_len⟩, fun v' hv' ↦ ?_⟩
    dsimp only at hv'
    rw [Γ.mem_children] at hv'
    obtain ⟨q', _, hq'_len⟩ := Γ.isTree.connected.exists_path_of_dist v' Γ.root
    have heq := (Γ.isTree.existsUnique_path u Γ.root).unique
      (SimpleGraph.Walk.isPath_of_length_eq_dist (SimpleGraph.Walk.cons hv'.1 q')
        (by simp [hq'_len, hv'.2])) hp_path
    simpa using congrArg (fun w : Γ.graph.Walk u Γ.root ↦ w.getVert 1) heq

/-- A dropout-tree is full when every leaf lies at level `1` (depth `L - 1`). -/
def IsFull : Prop := ∀ ℓ ∈ Γ.leaves, Γ.level ℓ = 1

theorem isFull_iff : Γ.IsFull ↔ ∀ ℓ ∈ Γ.leaves, Γ.level ℓ = 1 := Iff.rfl

/-- Subtype of directed child-to-parent edges `(v, u)` in `Γ`. -/
abbrev Edge : Type :=
  {p : Γ.V × Γ.V // Γ.graph.Adj p.2 p.1 ∧ Γ.graph.dist p.1 Γ.root + 1 = Γ.graph.dist p.2 Γ.root}

/-- Global mutual independence across all edge filter matrices in `Γ`. -/
def AllEdgesIndep : Prop := iIndepFun (fun (e : Γ.Edge) ω ↦ Γ.F e.1.1 e.1.2 e.2 ω) Γ.P

theorem allEdgesIndep_iff :
    Γ.AllEdgesIndep ↔ iIndepFun (fun (e : Γ.Edge) ω ↦ Γ.F e.1.1 e.1.2 e.2 ω) Γ.P := Iff.rfl

end DropoutTree

variable {d : ℕ} {ctx : FilteredBaseNet d}

theorem levelFin_eq_of_level_eq {Γ₁ Γ₂ : DropoutTree ctx} {v₁ : Γ₁.V} {v₂ : Γ₂.V}
    (h : Γ₁.level v₁ = Γ₂.level v₂) : Γ₁.levelFin v₁ = Γ₂.levelFin v₂ := by
  ext; exact h

theorem nodeLayerFin_eq_of_level_eq {Γ₁ Γ₂ : DropoutTree ctx} {v₁ : Γ₁.V} {v₂ : Γ₂.V}
    (h : Γ₁.level v₁ = Γ₂.level v₂) : Γ₁.nodeLayerFin v₁ = Γ₂.nodeLayerFin v₂ := by
  ext; simp [h]

end DropoutTreeDef

/-! ### Rescaled Weights, Tree Evaluation, and `ApProp` -/

section TreeEvaluation

variable {d : ℕ} {ctx : FilteredBaseNet d}

/-- Expected value matrix `E[F^{(u,v)}]` on an edge `u → v` of `Γ`. -/
noncomputable def expF (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root) :
    Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) ℝ :=
  Matrix.of fun r c ↦ ∫ ω, Γ.F v u h ω r c ∂Γ.P

@[simp]
theorem expF_apply (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)
    (r : Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
    (c : Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) :
    expF Γ v u h r c = ∫ ω, Γ.F v u h ω r c ∂Γ.P := rfl

theorem ctx_beta_le_expF (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)
    (r : Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
    (c : Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) :
    ctx.β ≤ expF Γ v u h r c := by
  let S : Set Γ.Ω := {ω | Γ.F v u h ω r c = 1}
  have hS : MeasurableSet S :=
    (measurableSet_singleton (1 : ℝ)).preimage (Matrix.measurable_apply.comp (Γ.F_meas v u h))
  have hfun : (fun ω ↦ Γ.F v u h ω r c) = S.indicator 1 := by
    ext ω
    rcases Γ.F_binary v u h ω r c with h0 | h1
    · have hnot : ω ∉ S := by
        rw [Set.mem_ofPred_eq, h0]
        norm_num
      simp [h0, hnot]
    · have hmem : ω ∈ S := h1
      simp [h1, hmem]
  rw [expF_apply, hfun, integral_indicator_one hS]
  exact Γ.F_prob_ge v u h r c

theorem expF_ne_zero (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)
    (r : Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
    (c : Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) :
    expF Γ v u h r c ≠ 0 :=
  (ctx.hβ_pos.trans_le (ctx_beta_le_expF Γ v u h r c)).ne'

/-- Rescaled weight matrix `V^e := W^e ÷ E[F^e]` on edge `u → v` of `Γ`. -/
noncomputable def V_rescaled (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root) :
    Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) ℝ :=
  matDiv (ctx.net.W (Γ.nodeLayerFin v)) (expF Γ v u h)

theorem V_rescaled_def (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root) :
    V_rescaled Γ v u h = matDiv (ctx.net.W (Γ.nodeLayerFin v)) (expF Γ v u h) := rfl

@[simp]
theorem V_rescaled_hadamard_expF (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root) :
    V_rescaled Γ v u h ⊙ expF Γ v u h = ctx.net.W (Γ.nodeLayerFin v) :=
  matDiv_hadamard_cancel _ _ (expF_ne_zero Γ v u h)

/-- Frobenius norm bound `‖V_rescaled Γ v u h ⊙ F‖ ≤ β⁻¹ ‖W^v‖` for `{0,1}`-valued `F`. -/
theorem norm_V_rescaled_hadamard_le (Γ : DropoutTree ctx) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)
    (A : Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) ℝ)
    (hA : ∀ r c, |A r c| ≤ 1) :
    ‖V_rescaled Γ v u h ⊙ A‖ ≤ ctx.β⁻¹ * ‖ctx.net.W (Γ.nodeLayerFin v)‖ := by
  have heq : V_rescaled Γ v u h ⊙ A =
      ctx.net.W (Γ.nodeLayerFin v) ⊙ Matrix.of (fun r c ↦ A r c / expF Γ v u h r c) := by
    ext r c
    simp only [V_rescaled, Matrix.hadamard_apply, matDiv_apply, Matrix.of_apply]
    ring
  rw [heq]
  refine frobenius_norm_hadamard_le _ _ (inv_nonneg.mpr ctx.hβ_pos.le) fun r c ↦ ?_
  have hexp_pos : 0 < expF Γ v u h r c := ctx.hβ_pos.trans_le (ctx_beta_le_expF Γ v u h r c)
  rw [Matrix.of_apply, abs_div, abs_of_pos hexp_pos, div_eq_mul_inv]
  calc |A r c| * (expF Γ v u h r c)⁻¹
      ≤ 1 * (expF Γ v u h r c)⁻¹ :=
        mul_le_mul_of_nonneg_right (hA r c) (inv_nonneg.mpr hexp_pos.le)
    _ = (expF Γ v u h r c)⁻¹ := one_mul _
    _ ≤ ctx.β⁻¹ := inv_anti₀ ctx.hβ_pos (ctx_beta_le_expF Γ v u h r c)

/-- Input space `Inp_Γ` indexed by the leaves of `Γ`, equipped with the supremum `Π`-norm. -/
abbrev Inp (Γ : DropoutTree ctx) : Type :=
  (ℓ : Γ.leaves) → EuclideanSpace ℝ (Fin (ctx.net.dims (Γ.levelFin ℓ.1)))

theorem dist_inp_le_iff {Γ : DropoutTree ctx} {x y : Inp Γ} {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ ℓ : Γ.leaves, dist (x ℓ) (y ℓ) ≤ r := by
  simp only [dist_eq_norm]
  exact pi_norm_le_iff_of_nonneg hr

/-- Distance on `Inp Γ` matching `max_{ℓ ∈ leaves Γ} ‖x^ℓ - y^ℓ‖`. -/
noncomputable def inpDist (Γ : DropoutTree ctx) (x y : Inp Γ) : ℝ := dist x y

/-- Generic recursive tree evaluation parameterized by effective edge matrices `M`. -/
noncomputable def phiRec (Γ : DropoutTree ctx)
    (M : ∀ v u : Γ.V, Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root →
      Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
        (Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) ℝ)
    (v : Γ.V) (xtilde : Inp Γ) : EuclideanSpace ℝ (Fin (ctx.net.dims (Γ.levelFin v))) :=
  if hv : v ∈ Γ.leaves then xtilde ⟨v, hv⟩
  else
    let j := Γ.nodeLayerFin v
    let avg : EuclideanSpace ℝ (Fin (ctx.net.dims j.succ)) :=
      ((Γ.children v).card : ℝ)⁻¹ • ∑ u ∈ (Γ.children v).attach,
        matVecMul (M v u.1 (Γ.mem_children.mp u.2))
          (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2) (phiRec Γ M u.1 xtilde))
    castDimVec (Γ.nodeLayerFin_succ_eq v) (applyActivation (ctx.net.σ j) (avg + ctx.net.b j))
termination_by Γ.level v
decreasing_by exact Γ.level_lt_of_mem_children u.2

private lemma phiRec_leaf (Γ : DropoutTree ctx) (M) {v : Γ.V} (hv : v ∈ Γ.leaves)
    (xtilde : Inp Γ) : phiRec Γ M v xtilde = xtilde ⟨v, hv⟩ := by
  rw [phiRec]; simp [hv]

private lemma phiRec_nonleaf (Γ : DropoutTree ctx) (M) {v : Γ.V} (hv : v ∉ Γ.leaves)
    (xtilde : Inp Γ) : phiRec Γ M v xtilde =
      castDimVec (Γ.nodeLayerFin_succ_eq v) (applyActivation (ctx.net.σ (Γ.nodeLayerFin v))
        (((Γ.children v).card : ℝ)⁻¹ • ∑ u ∈ (Γ.children v).attach,
          matVecMul (M v u.1 (Γ.mem_children.mp u.2))
            (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2) (phiRec Γ M u.1 xtilde)) +
          ctx.net.b (Γ.nodeLayerFin v))) := by
  conv_lhs => rw [phiRec]
  simp only [hv, ↓reduceDIte]

private lemma continuous_phiRec (Γ : DropoutTree ctx) (M) (v : Γ.V) :
    Continuous (fun xtilde : Inp Γ ↦ phiRec Γ M v xtilde) := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      Continuous (fun xtilde : Inp Γ ↦ phiRec Γ M v xtilde) := fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      by_cases hleaf : v ∈ Γ.leaves
      · simp_rw [phiRec_leaf Γ M hleaf]
        exact continuous_apply (⟨v, hleaf⟩ : Γ.leaves)
      · simp_rw [phiRec_nonleaf Γ M hleaf]
        exact (continuous_castDimVec (Γ.nodeLayerFin_succ_eq v)).comp
          ((continuous_applyActivation (ctx.net.hσ _) _).comp
            (((continuous_sum_finset _ fun u _ ↦ (continuous_matVecMul _).comp
              ((continuous_castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)).comp
                (ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega)))).const_smul
              ((Γ.children v).card : ℝ)⁻¹).add continuous_const))
  exact h (Γ.level v) v le_rfl

/-- Recursive stochastic evaluation `Φ^v_Γ(xtilde, ω)` at vertex `v` of `Γ`. -/
noncomputable def phiVertex (Γ : DropoutTree ctx) (v : Γ.V) (ω : Γ.Ω) (xtilde : Inp Γ) :
    EuclideanSpace ℝ (Fin (ctx.net.dims (Γ.levelFin v))) :=
  phiRec Γ (fun v u h ↦ V_rescaled Γ v u h ⊙ Γ.F v u h ω) v xtilde

theorem phiVertex_leaf (Γ : DropoutTree ctx) {v : Γ.V} (hv : v ∈ Γ.leaves)
    (ω : Γ.Ω) (xtilde : Inp Γ) :
    phiVertex Γ v ω xtilde = xtilde ⟨v, hv⟩ :=
  phiRec_leaf Γ _ hv xtilde

theorem phiVertex_nonleaf (Γ : DropoutTree ctx) {v : Γ.V} (hv : v ∉ Γ.leaves)
    (ω : Γ.Ω) (xtilde : Inp Γ) : phiVertex Γ v ω xtilde =
      castDimVec (Γ.nodeLayerFin_succ_eq v) (applyActivation (ctx.net.σ (Γ.nodeLayerFin v))
        (((Γ.children v).card : ℝ)⁻¹ • ∑ u ∈ (Γ.children v).attach,
          matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
            Γ.F v u.1 (Γ.mem_children.mp u.2) ω)
            (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
              (phiVertex Γ u.1 ω xtilde)) + ctx.net.b (Γ.nodeLayerFin v))) :=
  phiRec_nonleaf Γ _ hv xtilde

/-- Inductive norm bound `‖Φ^v_Γ(xtilde, ω)‖ < R_{level(v)} - 1` whenever all leaf inputs satisfy
`‖xtilde ℓ‖ < R_{level(ℓ)}` (`UADNNs.tex:2222-2251`). -/
theorem norm_phiVertex_lt_of_leaves_lt (Γ : DropoutTree ctx)
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq)
    (ω : Γ.Ω) {xtilde : Inp Γ}
    (hx : ∀ ℓ : Γ.leaves, ‖xtilde ℓ‖ < R_seq (Γ.levelFin ℓ.1) - 1) (v : Γ.V) :
    ‖phiVertex Γ v ω xtilde‖ < R_seq (Γ.levelFin v) - 1 := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      ‖phiVertex Γ v ω xtilde‖ < R_seq (Γ.levelFin v) - 1 := fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      by_cases hleaf : v ∈ Γ.leaves
      · rw [phiVertex_leaf Γ hleaf]
        exact hx ⟨v, hleaf⟩
      · rw [phiVertex_nonleaf Γ hleaf, norm_castEuclid]
        have hne : (Γ.children v).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ hleaf (Γ.mem_leaves.mpr hempty)
        have hcard_pos : (0 : ℝ) < (Γ.children v).card := Nat.cast_pos.mpr hne.card_pos
        let j := Γ.nodeLayerFin v
        have hR_succ : R_seq (Γ.levelFin v) = R_seq j.succ :=
          congrArg R_seq (Γ.nodeLayerFin_succ_eq v).symm
        rw [hR_succ]
        refine hR.2 j _ ?_
        have hterm_le : ∀ u ∈ (Γ.children v).attach,
            ‖matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
              Γ.F v u.1 (Γ.mem_children.mp u.2) ω)
              (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
                (phiVertex Γ u.1 ω xtilde))‖ ≤
              ctx.β⁻¹ * ‖ctx.net.W j‖ * R_seq j.castSucc := by
          intro u _
          have hu_ih := ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega)
          have hu_R : R_seq (Γ.levelFin u.1) = R_seq j.castSucc :=
            congrArg R_seq (Γ.levelFin_eq_castSucc_of_mem_children u.2)
          have hbin : ∀ r c, |Γ.F v u.1 (Γ.mem_children.mp u.2) ω r c| ≤ 1 := fun r c ↦ by
            rcases Γ.F_binary v u.1 (Γ.mem_children.mp u.2) ω r c with h | h <;> simp [h]
          calc ‖matVecMul _ _‖
              ≤ ‖V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
                  Γ.F v u.1 (Γ.mem_children.mp u.2) ω‖ *
                ‖castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
                  (phiVertex Γ u.1 ω xtilde)‖ := norm_matVecMul_le_frobenius _ _
            _ ≤ ctx.β⁻¹ * ‖ctx.net.W j‖ * R_seq j.castSucc := by
                rw [norm_castEuclid]
                exact mul_le_mul (norm_V_rescaled_hadamard_le Γ v u.1 _ _ hbin)
                  (by linarith [hu_ih, hu_R]) (norm_nonneg _)
                  (mul_nonneg (inv_nonneg.mpr ctx.hβ_pos.le) (norm_nonneg _))
        have havg_le : ‖((Γ.children v).card : ℝ)⁻¹ • ∑ u ∈ (Γ.children v).attach,
            matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
              Γ.F v u.1 (Γ.mem_children.mp u.2) ω)
              (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
                (phiVertex Γ u.1 ω xtilde))‖ ≤
            ctx.β⁻¹ * ‖ctx.net.W j‖ * R_seq j.castSucc := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
          calc ((Γ.children v).card : ℝ)⁻¹ * ‖∑ u ∈ (Γ.children v).attach, _‖
              ≤ ((Γ.children v).card : ℝ)⁻¹ * ∑ u ∈ (Γ.children v).attach, ‖_‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
            _ ≤ ((Γ.children v).card : ℝ)⁻¹ *
                ∑ _u ∈ (Γ.children v).attach, (ctx.β⁻¹ * ‖ctx.net.W j‖ * R_seq j.castSucc) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
                  (inv_nonneg.mpr hcard_pos.le)
            _ = ctx.β⁻¹ * ‖ctx.net.W j‖ * R_seq j.castSucc := by
                rw [Finset.sum_const, Finset.card_attach, ← Nat.cast_smul_eq_nsmul ℝ,
                  smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
        linarith
  exact h (Γ.level v) v le_rfl

/-- Recursive deterministic counterpart `Φ^v_{Γ_det}(xtilde)` replacing `F^e` with `E[F^e]`. -/
noncomputable def phiVertexDet (Γ : DropoutTree ctx) (v : Γ.V) (xtilde : Inp Γ) :
    EuclideanSpace ℝ (Fin (ctx.net.dims (Γ.levelFin v))) :=
  phiRec Γ (fun v u h ↦ V_rescaled Γ v u h ⊙ expF Γ v u h) v xtilde

theorem phiVertexDet_leaf (Γ : DropoutTree ctx) {v : Γ.V} (hv : v ∈ Γ.leaves) (xtilde : Inp Γ) :
    phiVertexDet Γ v xtilde = xtilde ⟨v, hv⟩ :=
  phiRec_leaf Γ _ hv xtilde

theorem phiVertexDet_nonleaf (Γ : DropoutTree ctx) {v : Γ.V} (hv : v ∉ Γ.leaves)
    (xtilde : Inp Γ) : phiVertexDet Γ v xtilde =
      castDimVec (Γ.nodeLayerFin_succ_eq v) (applyActivation (ctx.net.σ (Γ.nodeLayerFin v))
        (((Γ.children v).card : ℝ)⁻¹ • ∑ u ∈ (Γ.children v).attach,
          matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
            expF Γ v u.1 (Γ.mem_children.mp u.2))
            (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
              (phiVertexDet Γ u.1 xtilde)) + ctx.net.b (Γ.nodeLayerFin v))) :=
  phiRec_nonleaf Γ _ hv xtilde

/-- Scalar root evaluation `Φ^{v_0}_Γ(xtilde, ω) ∈ ℝ`. -/
noncomputable def phiGammaRoot (Γ : DropoutTree ctx) (ω : Γ.Ω) (xtilde : Inp Γ) : ℝ :=
  (phiVertex Γ Γ.root ω xtilde).ofLp ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩

theorem phiGammaRoot_def (Γ : DropoutTree ctx) (ω : Γ.Ω) (xtilde : Inp Γ) :
    phiGammaRoot Γ ω xtilde = (phiVertex Γ Γ.root ω xtilde).ofLp
      ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩ := rfl

/-- Scalar deterministic root evaluation `Φ^{v_0}_{Γ_det}(xtilde) ∈ ℝ`. -/
noncomputable def phiGammaDetRoot (Γ : DropoutTree ctx) (xtilde : Inp Γ) : ℝ :=
  (phiVertexDet Γ Γ.root xtilde).ofLp ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩

theorem phiGammaDetRoot_def (Γ : DropoutTree ctx) (xtilde : Inp Γ) :
    phiGammaDetRoot Γ xtilde = (phiVertexDet Γ Γ.root xtilde).ofLp
      ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩ := rfl

/-- Leaf transfer map `In_Γ : ℝ^d → Inp_Γ` mapping `x` at each leaf `ℓ` to the base-network
layer prefix `Ψ_{level(ℓ)} ∘ ... ∘ Ψ_1(x)`. -/
noncomputable def inGamma (Γ : DropoutTree ctx) (x : EuclideanSpace ℝ (Fin d)) : Inp Γ :=
  fun ℓ ↦ ctx.net.evalPrefix (Γ.level ℓ.1) (Γ.level_le ℓ.1) x

theorem continuous_inGamma (Γ : DropoutTree ctx) : Continuous (inGamma Γ) :=
  continuous_pi fun ℓ ↦ ctx.net.continuous_evalPrefix (Γ.level ℓ.1) (Γ.level_le ℓ.1)

theorem continuous_phiVertex (Γ : DropoutTree ctx) (v : Γ.V) (ω : Γ.Ω) :
    Continuous (fun xtilde : Inp Γ ↦ phiVertex Γ v ω xtilde) :=
  continuous_phiRec Γ _ v

theorem continuous_phiVertexDet (Γ : DropoutTree ctx) (v : Γ.V) :
    Continuous (fun xtilde : Inp Γ ↦ phiVertexDet Γ v xtilde) :=
  continuous_phiRec Γ _ v

theorem continuous_phiGammaRoot (Γ : DropoutTree ctx) (ω : Γ.Ω) :
    Continuous (phiGammaRoot Γ ω) :=
  (PiLp.continuous_apply 2 _ _).comp (continuous_phiVertex Γ Γ.root ω)

theorem continuous_phiGammaDetRoot (Γ : DropoutTree ctx) :
    Continuous (phiGammaDetRoot Γ) :=
  (PiLp.continuous_apply 2 _ _).comp (continuous_phiVertexDet Γ Γ.root)

theorem measurable_phiVertex (Γ : DropoutTree ctx) (v : Γ.V) (xtilde : Inp Γ) :
    Measurable (fun ω : Γ.Ω ↦ phiVertex Γ v ω xtilde) := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      Measurable (fun ω : Γ.Ω ↦ phiVertex Γ v ω xtilde) := fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      by_cases hleaf : v ∈ Γ.leaves
      · simp_rw [phiVertex_leaf Γ hleaf]
        exact measurable_const
      · simp_rw [phiVertex_nonleaf Γ hleaf]
        refine ((continuous_castDimVec (Γ.nodeLayerFin_succ_eq v)).comp
          (continuous_applyActivation (ctx.net.hσ _) _)).measurable.comp
          (((Finset.measurable_sum (Γ.children v).attach fun u _ ↦ ?_).const_smul
            ((Γ.children v).card : ℝ)⁻¹).add_const _)
        have hhad : Continuous (fun A : Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
            (Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) ℝ ↦
            V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙ A) :=
          continuous_pi fun r ↦ continuous_pi fun c ↦
            continuous_const.mul ((continuous_apply c).comp (continuous_apply r))
        exact (continuous_matVecMul_uncurry _ _).measurable.comp
          ((hhad.measurable.comp (Γ.F_meas v u.1 (Γ.mem_children.mp u.2))).prodMk
            ((continuous_castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)).measurable.comp
              (ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega))))
  exact h (Γ.level v) v le_rfl

/-- Joint measurability of `(ω, xtilde) ↦ Φ^v_Γ(xtilde, ω)` on `Γ.Ω × Inp Γ`. -/
theorem measurable_phiVertex_uncurry (Γ : DropoutTree ctx) (v : Γ.V) :
    Measurable (fun p : Γ.Ω × Inp Γ ↦ phiVertex Γ v p.1 p.2) := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      Measurable (fun p : Γ.Ω × Inp Γ ↦ phiVertex Γ v p.1 p.2) := fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      by_cases hleaf : v ∈ Γ.leaves
      · simp_rw [phiVertex_leaf Γ hleaf]
        exact (measurable_pi_apply (⟨v, hleaf⟩ : Γ.leaves)).comp measurable_snd
      · simp_rw [phiVertex_nonleaf Γ hleaf]
        refine ((continuous_castDimVec (Γ.nodeLayerFin_succ_eq v)).comp
          (continuous_applyActivation (ctx.net.hσ _) _)).measurable.comp
          (((Finset.measurable_sum (Γ.children v).attach fun u _ ↦ ?_).const_smul
            ((Γ.children v).card : ℝ)⁻¹).add_const _)
        have hhad : Continuous (fun A : Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin v).succ))
            (Fin (ctx.net.dims (Γ.nodeLayerFin v).castSucc)) ℝ ↦
            V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙ A) :=
          continuous_pi fun r ↦ continuous_pi fun c ↦
            continuous_const.mul ((continuous_apply c).comp (continuous_apply r))
        exact (continuous_matVecMul_uncurry _ _).measurable.comp
          (((hhad.measurable.comp (Γ.F_meas v u.1 (Γ.mem_children.mp u.2))).comp
              measurable_fst).prodMk
            ((continuous_castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)).measurable.comp
              (ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega))))
  exact h (Γ.level v) v le_rfl

theorem castEuclid_evalPrefix {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ ctx.net.L) (hk₂ : k₂ ≤ ctx.net.L)
    (h : k₁ = k₂) (x : EuclideanSpace ℝ (Fin d)) :
    castDimVec (Fin.ext h : (⟨k₁, Nat.lt_succ_of_le hk₁⟩ : Fin (ctx.net.L + 1)) =
      ⟨k₂, Nat.lt_succ_of_le hk₂⟩) (ctx.net.evalPrefix k₁ hk₁ x) =
    ctx.net.evalPrefix k₂ hk₂ x := by
  subst h; simp

theorem castEuclid_evalPrefix_succ (j : Fin ctx.net.L) (k : ℕ) (hk : k ≤ ctx.net.L)
    (h : j.succ = ⟨k, Nat.lt_succ_of_le hk⟩) (x : EuclideanSpace ℝ (Fin d)) :
    castDimVec h (ctx.net.evalLayer j (ctx.net.evalPrefix j.1 (Nat.le_of_lt j.isLt) x)) =
    ctx.net.evalPrefix k hk x := by
  rw [← FeedforwardNet.evalPrefix_succ]
  exact castEuclid_evalPrefix j.isLt hk (Fin.mk.inj h) x

theorem ofLp_evalPrefix_eq {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ ctx.net.L) (hk₂ : k₂ ≤ ctx.net.L)
    (h : k₁ = k₂) (x : EuclideanSpace ℝ (Fin d))
    (i₁ : Fin (ctx.net.dims ⟨k₁, Nat.lt_succ_of_le hk₁⟩))
    (i₂ : Fin (ctx.net.dims ⟨k₂, Nat.lt_succ_of_le hk₂⟩)) (hi : i₁.1 = i₂.1) :
    (ctx.net.evalPrefix k₁ hk₁ x).ofLp i₁ = (ctx.net.evalPrefix k₂ hk₂ x).ofLp i₂ := by
  subst h
  rw [Fin.ext hi]

/-- Deterministic tree evaluation on `inGamma Γ x` reproduces `ctx.net.evalPrefix (Γ.level v)` at
every vertex `v`. -/
theorem phiVertexDet_inGamma_eq_evalPrefix (Γ : DropoutTree ctx) (v : Γ.V)
    (x : EuclideanSpace ℝ (Fin d)) :
    phiVertexDet Γ v (inGamma Γ x) = ctx.net.evalPrefix (Γ.level v) (Γ.level_le v) x := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      phiVertexDet Γ v (inGamma Γ x) = ctx.net.evalPrefix (Γ.level v) (Γ.level_le v) x :=
    fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      by_cases hleaf : v ∈ Γ.leaves
      · rw [phiVertexDet_leaf Γ hleaf]; rfl
      · rw [phiVertexDet_nonleaf Γ hleaf]
        have hne : (Γ.children v).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ hleaf (Γ.mem_leaves.mpr hempty)
        have hterm : ∀ u ∈ (Γ.children v).attach,
            matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
                expF Γ v u.1 (Γ.mem_children.mp u.2))
              (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
                (phiVertexDet Γ u.1 (inGamma Γ x))) =
              matVecMul (ctx.net.W (Γ.nodeLayerFin v))
                (ctx.net.evalPrefix (Γ.nodeLayerFin v).1
                  (Nat.le_of_lt (Γ.nodeLayerFin v).isLt) x) := by
          intro u _
          rw [V_rescaled_hadamard_expF, ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega)]
          have heq_lvl : Γ.level u.1 = (Γ.nodeLayerFin v).1 := by
            have := Γ.level_mem_children u.2
            simp only [DropoutTree.nodeLayerFin_val]
            omega
          congr 1
          exact castEuclid_evalPrefix (Γ.level_le u.1)
            (Nat.le_of_lt (Γ.nodeLayerFin v).isLt) heq_lvl x
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach,
          ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_smul,
          ← FeedforwardNet.evalLayer_def]
        exact castEuclid_evalPrefix_succ (Γ.nodeLayerFin v) (Γ.level v) (Γ.level_le v)
          (Γ.nodeLayerFin_succ_eq v) x
  exact h (Γ.level v) v le_rfl

/-- At the root of any dropout-tree `Γ`, deterministic evaluation on `inGamma Γ x` equals
`ctx.net.eval x`. -/
theorem phiVertexDet_inGamma_eq_eval (Γ : DropoutTree ctx) (x : EuclideanSpace ℝ (Fin d)) :
    phiGammaDetRoot Γ (inGamma Γ x) = ctx.net.eval x := by
  rw [phiGammaDetRoot, phiVertexDet_inGamma_eq_evalPrefix, FeedforwardNet.eval_def]
  exact ofLp_evalPrefix_eq (Γ.level_le Γ.root) le_rfl Γ.level_root x _ _ rfl

/-- Supremum approximation error over `x ∈ closedBall 0 ctx.R` and
`xtilde ∈ closedBall (inGamma Γ x) δ` for a given outcome `ω`. -/
noncomputable def apSup (Γ : DropoutTree ctx) (δ : ℝ) (ω : Γ.Ω) : ℝ :=
  let dom : Set (EuclideanSpace ℝ (Fin d) × Inp Γ) :=
    {p | p.1 ∈ Metric.closedBall 0 ctx.R ∧ p.2 ∈ Metric.closedBall (inGamma Γ p.1) δ}
  sSup ((fun p : EuclideanSpace ℝ (Fin d) × Inp Γ ↦
    |phiGammaRoot Γ ω p.2 - phiGammaDetRoot Γ (inGamma Γ p.1)|) '' dom)

theorem continuous_apIntegrand (Γ : DropoutTree ctx) (ω : Γ.Ω) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × Inp Γ ↦
      |phiGammaRoot Γ ω p.2 - phiGammaDetRoot Γ (inGamma Γ p.1)|) :=
  Continuous.abs (Continuous.sub
    ((continuous_phiGammaRoot Γ ω).comp continuous_snd)
    ((continuous_phiGammaDetRoot Γ).comp ((continuous_inGamma Γ).comp continuous_fst)))

theorem le_apSup {Γ : DropoutTree ctx} {δ : ℝ} (ω : Γ.Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 ctx.R)
    {xtilde : Inp Γ} (hxtilde : xtilde ∈ Metric.closedBall (inGamma Γ x) δ) :
    |phiGammaRoot Γ ω xtilde - phiGammaDetRoot Γ (inGamma Γ x)| ≤ apSup Γ δ ω :=
  le_csSup ((isCompact_closedBall_prod_graph (continuous_inGamma Γ)).image
    (continuous_apIntegrand Γ ω)).bddAbove ⟨⟨x, xtilde⟩, ⟨hx, hxtilde⟩, rfl⟩

theorem measurable_apSup (Γ : DropoutTree ctx) (δ : ℝ) : Measurable (apSup Γ δ) :=
  measurable_sSup_compact_of_continuous (isCompact_closedBall_prod_graph (continuous_inGamma Γ))
    (fun p _ ↦ continuous_abs.measurable.comp (Measurable.sub
      ((PiLp.continuous_apply 2 _ _).measurable.comp (measurable_phiVertex Γ Γ.root p.2))
      measurable_const))
    (fun ω ↦ (continuous_apIntegrand Γ ω).continuousOn)

/-- Property `ApProp_Γ(δ, ε)` (`\propprob_\Gamma(\delta, \epsilon)`): with probability
`< (ε / (4 R_L))^q`, the supremum error between `Φ^{v_0}_Γ(xtilde)` and
`Φ^{v_0}_{Γ_det}(In_Γ(x))` exceeds `ε / 2`. -/
def ApProp (Γ : DropoutTree ctx) (R_seq : Fin (ctx.net.L + 1) → ℝ) (δ ε : ℝ) : Prop :=
  let R_L := R_seq ⟨ctx.net.L, Nat.lt_succ_self ctx.net.L⟩
  Γ.P.real {ω | ε / 2 < apSup Γ δ ω} < (ε / (4 * R_L)) ^ ctx.q

theorem ApProp_iff (Γ : DropoutTree ctx) (R_seq : Fin (ctx.net.L + 1) → ℝ) (δ ε : ℝ) :
    ApProp Γ R_seq δ ε ↔
      Γ.P.real {ω | ε / 2 < apSup Γ δ ω} <
        (ε / (4 * R_seq ⟨ctx.net.L, Nat.lt_succ_self ctx.net.L⟩)) ^ ctx.q :=
  Iff.rfl

/-- Trivial single-vertex dropout-tree `{root}`. -/
noncomputable def trivialTree (ctx : FilteredBaseNet d) : DropoutTree ctx where
  V := PUnit
  graph := ⊥
  isTree := SimpleGraph.IsTree.of_subsingleton
  root := PUnit.unit
  depth_le _ := by simp
  Ω := PUnit
  mΩ := ⊤
  P := Measure.dirac PUnit.unit
  F _ _ h := False.elim h.1
  F_meas _ _ h := False.elim h.1
  F_binary _ _ h := False.elim h.1
  F_prob_ge _ _ h := False.elim h.1
  children_indep _ := iIndepFun.of_subsingleton (μ := Measure.dirac PUnit.unit)
  children_ident _ _ _ h₁ := False.elim h₁.1

theorem trivialTree_V_eq_root (ctx : FilteredBaseNet d) (v : (trivialTree ctx).V) :
    v = (trivialTree ctx).root := rfl

theorem trivialTree_Omega_def (ctx : FilteredBaseNet d) :
    (trivialTree ctx).Ω = PUnit := rfl

theorem trivialTree_P_def (ctx : FilteredBaseNet d) :
    (trivialTree ctx).P = Measure.dirac PUnit.unit := rfl

theorem trivialTree_allEdgesIndep (ctx : FilteredBaseNet d) : (trivialTree ctx).AllEdgesIndep := by
  have : Subsingleton (trivialTree ctx).Edge :=
    ⟨fun e _ ↦ False.elim (by simpa [trivialTree] using e.2.1)⟩
  exact iIndepFun.of_subsingleton

/-- The trivial single-vertex tree satisfies `ApProp` for any `0 < δ < ε / 2`. -/
theorem trivialTree_apProp (ctx : FilteredBaseNet d)
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq)
    {ε δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_lt : δ < ε / 2) :
    ApProp (trivialTree ctx) R_seq δ ε := by
  let Γ := trivialTree ctx
  have hroot_leaf : Γ.root ∈ Γ.leaves := by
    rw [Γ.mem_leaves, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [Γ.mem_children] at hu
    exact hu.1
  have h_empty : {ω : Γ.Ω | ε / 2 < apSup Γ δ ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    refine csSup_le ⟨_, ⟨⟨0, inGamma Γ 0⟩,
      ⟨by simp [Metric.mem_closedBall, ctx.hR.le], by simp [Metric.mem_closedBall, hδ_pos.le]⟩,
      rfl⟩⟩ ?_
    rintro _ ⟨⟨x, xtilde⟩, ⟨_, hxtilde⟩, rfl⟩
    dsimp only [phiGammaRoot, phiGammaDetRoot]
    rw [phiVertex_leaf Γ hroot_leaf, phiVertexDet_leaf Γ hroot_leaf, ← PiLp.sub_apply]
    have hdist := (dist_inp_le_iff hδ_pos.le).mp hxtilde ⟨Γ.root, hroot_leaf⟩
    exact ((PiLp.norm_apply_le _ _).trans (by simpa [dist_eq_norm] using hdist)).trans hδ_lt.le
  rw [ApProp, h_empty, measureReal_empty]
  exact Real.rpow_pos_of_pos (div_pos hε (mul_pos (by norm_num) (hR.pos _))) ctx.q

end TreeEvaluation

end Papers.arxiv_2012_10351
