module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.CauchyGraph
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2003_09215.Vandermonde
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Cauchy Identity and Cauchy Determinant via the LGV Lemma (`arXiv:2003.09215`)

Formalization of Section 4 (, lines 221–258) of Rui Xiong, *Schur Polynomials
through Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`,
`SchurPolynomialsThroughLGVLemma.tex`), proved under standard Lean
axioms via the paper's Lindström–Gessel–Viennot cut along `y = n + 1/2` (building on the digraph
and cut equivalences in `Papers.arxiv_2003_09215.CauchyGraph`).

## Main declarations & source correspondence

1. **Geometric series and cutoff limit** (Section 4, lines 238–239):
   `cauchyGeomSeries_mul_one_sub_eq_one`, `cauchyCutoffPathWeightSum_tendsto_inv`,
   `cauchySeries_tsum_eq_inv`.
2. **LGV on the cutoff box and Young-diagram cut factorization** (Section 4, lines 225–242):
   `cauchyCutoff_nonIntersecting_perm_eq_one`,
   `det_cauchyCutoffPathWeightSum_eq_sum_nonIntersecting`, `boundedYoungDiagrams`,
   `mem_boundedYoungDiagrams`, `det_cauchyCutoffPathWeightSum_eq_sum_youngDiagram`.
3. **Cauchy identity and Cauchy determinant** (Section 4, lines 225–257):
   `det_cauchyPowerSeries_eq_vandermonde_mul_sum_schur`, `det_cauchyRecipCleared`,
   `det_cauchyRecipMatrix`, `det_cauchyRecipMatrix_div_vandermonde`,
   `cauchyIdentity_powerSeries`, `cauchyIdentity_degree`,
   `cauchyIdentity_cutoff_tendsto`, `cauchyIdentity_witness_fin_two`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  line 233 assigns upper horizontal arcs `(i + 1, j) → (i, j)` (`j ≥ n + 1`) weight
  `y_{2n - j} - y_{i + 2n - j}`, which at `j = 2n` reads `y_0 - y_i` instead of `y_1 - y_{i + 1}`
  for `b_1 = (1, 2n)` (documented and repaired in `CauchyGraph.lean` and `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

/-! ### Geometric series and analytic cutoff convergence -/

section SeriesLimits

/-- Formal power series inversion: `∑_{k ≥ 0} (a * b)^k T^k` inverts `1 - (a * b) T` in
`PowerSeries R`. -/
theorem cauchyGeomSeries_mul_one_sub_eq_one {R : Type*} [CommRing R] (a b : R) :
    PowerSeries.mk (fun k : ℕ ↦ (a * b) ^ k) * (1 - PowerSeries.C (a * b) * PowerSeries.X) = 1 :=
  TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (a * b)

/-- Over a normed field `K` with `‖x (i + 1) * y (j + 1)‖ < 1`, the cutoff path-weight sums
converge to `(1 - x (i + 1) * y (j + 1))⁻¹` as `M → ∞`. -/
theorem cauchyCutoffPathWeightSum_tendsto_inv {K : Type*} [NormedField K]
    (n : ℕ) (x y : ℤ → K)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) (hy : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → y k = 0)
    (i j : Fin n) (hnorm : ‖x ((i : ℤ) + 1) * y ((j : ℤ) + 1)‖ < 1) :
    Filter.Tendsto (fun M : ℕ ↦ cauchyCutoffPathWeightSum n M x y
        (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j))
      Filter.atTop (nhds (1 - x ((i : ℤ) + 1) * y ((j : ℤ) + 1))⁻¹) := by
  simp_rw [cauchyCutoffPathWeightSum_eq_sum_pow n _ x y hx hy i j]
  exact ((hasSum_geometric_of_norm_lt_one hnorm).tendsto_sum_nat).comp
    (Filter.tendsto_add_atTop_nat 1)

/-- Infinite-sum form over a normed field `K`:
`∑' k : ℕ, (u i * v j)^k = (1 - u i * v j)⁻¹` whenever `‖u i * v j‖ < 1`. -/
theorem cauchySeries_tsum_eq_inv {K : Type*} [NormedField K] {n : ℕ}
    (u v : Fin n → K) (i j : Fin n) (hnorm : ‖u i * v j‖ < 1) :
    (∑' k : ℕ, (u i * v j) ^ k) = (1 - u i * v j)⁻¹ := tsum_geometric_of_norm_lt_one hnorm

end SeriesLimits

/-! ### LGV on the cutoff box and Young-diagram cut factorization -/

section CutoffLGV

private lemma cauchyCutoff_nonIntersecting_order {n M : ℕ} (hn : 1 ≤ n)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ < i₂)
    {hu₁ : (cauchyCutoffSource n M i₁).1.2 ≤ (n : ℤ)}
    {hv₁ : (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M j₁).1.2}
    {hu₂ : (cauchyCutoffSource n M i₂).1.2 ≤ (n : ℤ)}
    {hv₂ : (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M j₂).1.2}
    (s₁ : Σ c : Fin (M + 1),
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
          (cauchyCutoffSource n M i₁) (cutLowerVertex n M hn c) ×
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
          (cutUpperVertex n M hn c) (cauchyCutoffTarget n M j₁))
    (s₂ : Σ c : Fin (M + 1),
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
          (cauchyCutoffSource n M i₂) (cutLowerVertex n M hn c) ×
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
          (cutUpperVertex n M hn c) (cauchyCutoffTarget n M j₂))
    (hdisj : TauCeti.AreVertexDisjoint
        (cauchyCutWalkEquiv n M hn hu₁ hv₁ s₁)
        (cauchyCutWalkEquiv n M hn hu₂ hv₂ s₂)) :
    s₂.1 < s₁.1 ∧ j₁ < j₂ := by
  obtain ⟨hdisj_low, hdisj_up⟩ :=
    (areVertexDisjoint_cauchyCutWalkEquiv_iff hn hu₁ hv₁ hu₂ hv₂ s₁ s₂).mp hdisj
  have hlo₁ : (cutLowerVertex n M hn s₁.1).1.2 ≤ (n : ℤ) := by rw [cutLowerVertex_coe]
  have hlo₂ : (cutLowerVertex n M hn s₂.1).1.2 ≤ (n : ℤ) := by rw [cutLowerVertex_coe]
  have hup₁ : (n : ℤ) + 1 ≤ (cutUpperVertex n M hn s₁.1).1.2 := by rw [cutUpperVertex_coe]
  have hup₂ : (n : ℤ) + 1 ≤ (cutUpperVertex n M hn s₂.1).1.2 := by rw [cutUpperVertex_coe]
  have hc_lt : s₂.1 < s₁.1 := by
    by_contra hle
    have hcle : (s₁.1 : ℤ) ≤ (s₂.1 : ℤ) := Int.ofNat_le.mpr (not_lt.mp hle)
    have hi2 := i₂.isLt
    refine not_areVertexDisjoint_of_cross_left_top
      (lowerWalkEquivLattice hlo₁ s₁.2.1) (lowerWalkEquivLattice hlo₂ s₂.2.1)
      (by simp) (by simp; omega) (by simp; omega) (by simp) (by simp; omega) ?_
    exact (areVertexDisjoint_lowerWalkEquivLattice_iff hlo₁ hlo₂ s₁.2.1 s₂.2.1).mpr hdisj_low
  refine ⟨hc_lt, ?_⟩
  by_contra hle_j
  rcases eq_or_lt_of_le (not_lt.mp hle_j) with rfl | hj_lt
  · exact (TauCeti.areVertexDisjoint_iff.mp hdisj_up) (cauchyCutoffTarget n M j₂)
      (@Quiver.Path.end_mem_vertices _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ _ _ s₁.2.2)
      (@Quiver.Path.end_mem_vertices _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ _ _ s₂.2.2)
  · have hj1 := j₁.isLt
    refine not_areVertexDisjoint_of_cross_left_top
      (upperWalkEquivLattice hup₂ s₂.2.2) (upperWalkEquivLattice hup₁ s₁.2.2)
      (by simp [reflectPoint_def]) (by simp [reflectPoint_def]; omega)
      (by simp [reflectPoint_def]; omega) (by simp [reflectPoint_def])
      (by simp [reflectPoint_def]; omega) ?_
    exact (areVertexDisjoint_upperWalkEquivLattice_iff hup₂ hup₁ s₂.2.2 s₁.2.2).mpr hdisj_up.symm

/-- **Order preservation of non-intersecting path tuples in `cauchyCutoffDigraph n M`**:
every non-intersecting tuple from `cauchyCutoffSource n M` to `cauchyCutoffTarget n M ∘ σ` forces
`σ = 1`. -/
theorem cauchyCutoff_nonIntersecting_perm_eq_one {n M : ℕ} (σ : Equiv.Perm (Fin n))
    (P : TauCeti.PathTuple (cauchyCutoffDigraph n M).AdjHom
      (cauchyCutoffSource n M) (cauchyCutoffTarget n M) σ)
    (hP : TauCeti.IsNonIntersecting P) : σ = 1 := by
  by_cases hn0 : n = 0
  · subst hn0; exact Subsingleton.elim σ 1
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hmono : StrictMono σ := fun i₁ i₂ hi ↦ by
    have hu₁ : (cauchyCutoffSource n M i₁).1.2 ≤ (n : ℤ) := by have := i₁.isLt; simp; omega
    have hv₁ : (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M (σ i₁)).1.2 := by
      have := (σ i₁).isLt; simp; omega
    have hu₂ : (cauchyCutoffSource n M i₂).1.2 ≤ (n : ℤ) := by have := i₂.isLt; simp; omega
    have hv₂ : (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M (σ i₂)).1.2 := by
      have := (σ i₂).isLt; simp; omega
    let s₁ := (cauchyCutWalkEquiv n M hn hu₁ hv₁).symm (P i₁)
    let s₂ := (cauchyCutWalkEquiv n M hn hu₂ hv₂).symm (P i₂)
    have hdisj := (TauCeti.isNonIntersecting_iff.mp hP) hi.ne
    rw [← (cauchyCutWalkEquiv n M hn hu₁ hv₁).apply_symm_apply (P i₁),
      ← (cauchyCutWalkEquiv n M hn hu₂ hv₂).apply_symm_apply (P i₂)] at hdisj
    exact (cauchyCutoff_nonIntersecting_order hn hi s₁ s₂ hdisj).2
  have hge_of_mono : ∀ (τ : Fin n → Fin n), StrictMono τ → ∀ a : Fin n, (a : ℕ) ≤ (τ a : ℕ) :=
    fun τ hτ a ↦ by
      induction hc : (a : ℕ) generalizing a with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hlt : (⟨m, by omega⟩ : Fin n) < a := Fin.lt_def.mpr (show m < (a : ℕ) by omega)
        have := hτ hlt; have := ih ⟨m, by omega⟩ rfl; exact Nat.succ_le_of_lt (by omega)
  have hinv : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hle; exact absurd (hmono.monotone (not_lt.mp hle)) (by simpa using not_le_of_gt hab)
  ext i
  exact Nat.le_antisymm (by simpa using hge_of_mono σ.symm hinv (σ i)) (hge_of_mono σ hmono i)

/-- **LGV identity on `cauchyCutoffDigraph n M`**: the determinant of the cutoff path-weight matrix
equals the sum of weights of non-intersecting path tuples from `a_i` to `b_i` (`σ = 1`). -/
theorem det_cauchyCutoffPathWeightSum_eq_sum_nonIntersecting {R : Type*} [CommRing R]
    (n M : ℕ) (x y : ℤ → R) :
    (Matrix.of fun i j : Fin n ↦ cauchyCutoffPathWeightSum n M x y
        (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j)).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset
          (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cauchyCutoffDigraph n M))
          (cauchyCutoffSource n M) (cauchyCutoffTarget n M) 1,
        TauCeti.pathTupleWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) P :=
  Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_id
    (isAcyclic_cauchyCutoffDigraph n M) (fun a b _ ↦ cauchyWeight n x y a.1 b.1)
    (cauchyCutoffSource n M) (cauchyCutoffTarget n M)
    fun σ hσ P hP ↦ hσ (cauchyCutoff_nonIntersecting_perm_eq_one σ P hP)

/-- Finite set of Young diagrams fitting inside the `n × k` rectangle (`μ.colLen 0 ≤ n` and
`μ.rowLen 0 ≤ k`). -/
noncomputable def boundedYoungDiagrams (n k : ℕ) : Finset YoungDiagram := by
  classical
  exact ((Fintype.piFinset fun _ : Fin n ↦ Finset.Iic k).filter
    fun f : Fin n → ℕ ↦ Antitone f).attach.image fun s ↦
      YoungDiagram.ofRowLensFin s.1 (Finset.mem_filter.mp s.2).2

theorem mem_boundedYoungDiagrams {n k : ℕ} {μ : YoungDiagram} :
    μ ∈ boundedYoungDiagrams n k ↔ μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ k := by
  classical
  unfold boundedYoungDiagrams
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_Iic]
  refine ⟨?_, fun ⟨hcol, hrow⟩ ↦ ⟨fun i : Fin n ↦ μ.rowLen i,
    ⟨fun i ↦ (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hrow, fun _ _ h ↦ μ.rowLen_anti _ _ h⟩,
    YoungDiagram.ofRowLensFin_rowLen μ hcol⟩⟩
  rintro ⟨f, ⟨hfle, hfanti⟩, rfl⟩; refine ⟨YoungDiagram.colLen_zero_ofRowLensFin_le f hfanti, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hfanti le_rfl]
    exact Nat.zero_le k
  · exact (YoungDiagram.rowLen_ofRowLensFin f hfanti ⟨0, Nat.pos_of_ne_zero hn0⟩).trans_le
      (hfle ⟨0, Nat.pos_of_ne_zero hn0⟩)

private lemma sum_card_Ioi_fin (n : ℕ) : ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
  simp_rw [show ∀ m (i : Fin m), (Finset.Ioi i).card = m - 1 - (i : ℕ) from fun m i ↦ by
    rw [show Finset.Ioi i = (Finset.Ico ((i : ℕ) + 1) m).attach.map
        ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩,
          fun _ _ h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ by
      ext j; simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Ico]
      exact ⟨fun h ↦ ⟨j.1, ⟨h, j.isLt⟩, Fin.ext rfl⟩,
        fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ by subst h2; exact h1⟩,
      Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ,
      show ∀ k : Fin m, m - ((k : ℕ) + 1) = m - 1 - (k : ℕ) from fun _ ↦ by omega]
    rw [ih, add_comm]

private lemma det_pow_betaNumber_eq_vandermonde_mul_schur {R : Type*} [CommRing R] {n : ℕ}
    (u : Fin n → R) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    (Matrix.of fun i j : Fin n ↦ u i ^ μ.betaNumber n j).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
        MvPolynomial.aeval u (TauCeti.diagramSchurPoly n R μ) := by
  have hbi := congrArg (MvPolynomial.aeval u)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) n μ hμ)
  rw [map_mul, show MvPolynomial.aeval u (TauCeti.alternant (Fin n) R fun j ↦ μ.betaNumber n j) =
      (Matrix.of fun i j : Fin n ↦ u i ^ μ.betaNumber n j).det by
    rw [TauCeti.alternant_def, AlgHom.map_det]; congr 1; ext i j; simp,
    show MvPolynomial.aeval u (TauCeti.alternant (Fin n) R fun j ↦ n - 1 - (j : ℕ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) by
      rw [show (fun j : Fin n ↦ n - 1 - (j : ℕ)) = (fun j : Fin n ↦ (j : ℕ)) ∘ Fin.revPerm from
          funext fun j ↦ by simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]; omega,
        TauCeti.alternant_comp_perm, TauCeti.alternant_fin_val_eq_vandermonde,
        Fin.sign_revPerm, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
      simp only [map_prod, map_sub, MvPolynomial.aeval_X]
      rw [show ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) =
          ((-1 : R) ^ n.choose 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i) by
        rw [show ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) =
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((-1 : R) * (u j - u i)) from
          Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring]
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
        rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (Finset.Ioi i).card) (-1 : R),
          sum_card_Ioi_fin]]; push_cast; rfl,
    mul_comm] at hbi
  exact hbi.symm

private def walkCast {V : Type*} {Q : V → V → Type*} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (p : TauCeti.ArrowWalk Q a b) :
    TauCeti.ArrowWalk Q a' b' := by
  subst ha; subst hb; exact p

private lemma walkCast_self {V : Type*} {Q : V → V → Type*} {a b : V}
    (ha : a = a) (hb : b = b) (p : TauCeti.ArrowWalk Q a b) :
    walkCast ha hb p = p := rfl

private lemma pathWeight_walkCast {V R : Type*} {Q : V → V → Type*} [Monoid R]
    (w : ∀ x y, Q x y → R) {a b a' b' : V} (ha : a = a') (hb : b = b')
    (p : TauCeti.ArrowWalk Q a b) :
    TauCeti.pathWeight w (walkCast ha hb p) = TauCeti.pathWeight w p := by
  subst ha; subst hb; rfl

private lemma areVertexDisjoint_walkCast {V : Type*} {Q : V → V → Type*}
    {a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' : V}
    (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
    (p₁ : TauCeti.ArrowWalk Q a₁ b₁) (p₂ : TauCeti.ArrowWalk Q a₂ b₂) :
    TauCeti.AreVertexDisjoint (walkCast ha₁ hb₁ p₁) (walkCast ha₂ hb₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  subst ha₁; subst hb₁; subst ha₂; subst hb₂; rfl

private lemma walkCast_walkCast {V : Type*} {Q : V → V → Type*}
    {a b a' b' a'' b'' : V} (ha : a = a') (hb : b = b') (ha' : a' = a'') (hb' : b' = b'')
    (p : TauCeti.ArrowWalk Q a b) :
    walkCast ha' hb' (walkCast ha hb p) = walkCast (ha.trans ha') (hb.trans hb') p := by
  subst ha; subst hb; subst ha'; subst hb'; rfl

private def idWalkCast {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} (P : TauCeti.PathTuple Q a b 1) (i : Fin n) :
    TauCeti.ArrowWalk Q (a i) (b i) :=
  walkCast rfl (congrArg b (Equiv.Perm.one_apply i)) (P i)

private def mkIdPathTuple {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} (P : ∀ i : Fin n, TauCeti.ArrowWalk Q (a i) (b i)) :
    TauCeti.PathTuple Q a b 1 :=
  fun i ↦ walkCast rfl (congrArg b (Equiv.Perm.one_apply i).symm) (P i)

private lemma idWalkCast_mkIdPathTuple {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} (P : ∀ i : Fin n, TauCeti.ArrowWalk Q (a i) (b i)) (i : Fin n) :
    idWalkCast (mkIdPathTuple P) i = P i :=
  (walkCast_walkCast _ _ _ _ (P i)).trans (walkCast_self _ _ (P i))

private lemma mkIdPathTuple_idWalkCast {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} (P : TauCeti.PathTuple Q a b 1) :
    mkIdPathTuple (idWalkCast P) = P :=
  funext fun i ↦ (walkCast_walkCast _ _ _ _ (P i)).trans (walkCast_self _ _ (P i))

private lemma idWalkCast_injective {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} {P₁ P₂ : TauCeti.PathTuple Q a b 1}
    (h : ∀ i, idWalkCast P₁ i = idWalkCast P₂ i) : P₁ = P₂ := by
  calc P₁ = mkIdPathTuple (idWalkCast P₁) := (mkIdPathTuple_idWalkCast P₁).symm
    _ = mkIdPathTuple (idWalkCast P₂) := congrArg mkIdPathTuple (funext h)
    _ = P₂ := mkIdPathTuple_idWalkCast P₂

private lemma mkIdPathTuple_injective {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} {P₁ P₂ : ∀ i : Fin n, TauCeti.ArrowWalk Q (a i) (b i)}
    (h : mkIdPathTuple P₁ = mkIdPathTuple P₂) : P₁ = P₂ := by
  funext i
  calc P₁ i = idWalkCast (mkIdPathTuple P₁) i := (idWalkCast_mkIdPathTuple P₁ i).symm
    _ = idWalkCast (mkIdPathTuple P₂) i := by rw [h]
    _ = P₂ i := idWalkCast_mkIdPathTuple P₂ i

private lemma areVertexDisjoint_idWalkCast {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} (P : TauCeti.PathTuple Q a b 1) (i₁ i₂ : Fin n) :
    TauCeti.AreVertexDisjoint (idWalkCast P i₁) (idWalkCast P i₂) ↔
      TauCeti.AreVertexDisjoint (P i₁) (P i₂) :=
  areVertexDisjoint_walkCast _ _ _ _ _ _

private lemma areVertexDisjoint_mkIdPathTuple {V : Type*} {Q : V → V → Type*} {n : ℕ}
    {a b : Fin n → V} (P : ∀ i : Fin n, TauCeti.ArrowWalk Q (a i) (b i)) (i₁ i₂ : Fin n) :
    TauCeti.AreVertexDisjoint (mkIdPathTuple P i₁) (mkIdPathTuple P i₂) ↔
      TauCeti.AreVertexDisjoint (P i₁) (P i₂) :=
  areVertexDisjoint_walkCast _ _ _ _ _ _

private lemma pathWeight_idWalkCast {V R : Type*} {Q : V → V → Type*} [Monoid R]
    (w : ∀ x y, Q x y → R) {n : ℕ} {a b : Fin n → V}
    (P : TauCeti.PathTuple Q a b 1) (i : Fin n) :
    TauCeti.pathWeight w (idWalkCast P i) = TauCeti.pathWeight w (P i) :=
  pathWeight_walkCast w _ _ (P i)

private lemma pathWeight_mkIdPathTuple {V R : Type*} {Q : V → V → Type*} [Monoid R]
    (w : ∀ x y, Q x y → R) {n : ℕ} {a b : Fin n → V}
    (P : ∀ i : Fin n, TauCeti.ArrowWalk Q (a i) (b i)) (i : Fin n) :
    TauCeti.pathWeight w (mkIdPathTuple P i) = TauCeti.pathWeight w (P i) :=
  pathWeight_walkCast w _ _ (P i)

private lemma cauchyCutSigma_eq {n M : ℕ} {hn : 1 ≤ n}
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))} {c₀ : Fin (M + 1)}
    {s₁ s₂ : Σ c : Fin (M + 1),
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c) ×
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v}
    (hc₁ : s₁.1 = c₀) (hc₂ : s₂.1 = c₀)
    (hlo : walkCast rfl (congrArg (cutLowerVertex n M hn) hc₁) s₁.2.1 =
      walkCast rfl (congrArg (cutLowerVertex n M hn) hc₂) s₂.2.1)
    (hup : walkCast (congrArg (cutUpperVertex n M hn) hc₁) rfl s₁.2.2 =
      walkCast (congrArg (cutUpperVertex n M hn) hc₂) rfl s₂.2.2) :
    s₁ = s₂ := by
  rcases s₁ with ⟨c₁, p₁, p₂⟩
  rcases s₂ with ⟨c₂, q₁, q₂⟩
  dsimp only at hc₁ hc₂
  subst hc₁; subst hc₂
  rw [walkCast_self, walkCast_self] at hlo hup
  subst hlo; subst hup; rfl

private lemma cutLower_of_sigma_eq {n M : ℕ} {hn : 1 ≤ n}
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))} {c₀ : Fin (M + 1)}
    {s : Σ c : Fin (M + 1),
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c) ×
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v}
    {a : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c₀)}
    {b : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c₀) v}
    (hc : s.1 = c₀) (hs : s = ⟨c₀, (a, b)⟩) :
    walkCast rfl (congrArg (cutLowerVertex n M hn) hc) s.2.1 = a := by
  subst hs; rfl

private lemma cutUpper_of_sigma_eq {n M : ℕ} {hn : 1 ≤ n}
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))} {c₀ : Fin (M + 1)}
    {s : Σ c : Fin (M + 1),
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c) ×
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v}
    {a : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c₀)}
    {b : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c₀) v}
    (hc : s.1 = c₀) (hs : s = ⟨c₀, (a, b)⟩) :
    walkCast (congrArg (cutUpperVertex n M hn) hc) rfl s.2.2 = b := by
  subst hs; rfl

private noncomputable def cutYoungDiagram {n M : ℕ} (hn : 1 ≤ n)
    (P : TauCeti.PathTuple (cauchyCutoffDigraph n M).AdjHom
      (cauchyCutoffSource n M) (cauchyCutoffTarget n M) 1)
    (hP : TauCeti.IsNonIntersecting P) : YoungDiagram :=
  have hu : ∀ i : Fin n, (cauchyCutoffSource n M i).1.2 ≤ (n : ℤ) := fun i ↦ by
    have := i.isLt; simp; omega
  have hv : ∀ i : Fin n, (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M i).1.2 := fun i ↦ by
    have := i.isLt; simp; omega
  let c : Fin n → Fin (M + 1) := fun i ↦
    ((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).1
  have hanti : StrictAnti (fun i : Fin n ↦ (c i : ℕ)) := fun i₁ i₂ hi ↦ by
    have hdisj : TauCeti.AreVertexDisjoint (idWalkCast P i₁) (idWalkCast P i₂) :=
      (areVertexDisjoint_idWalkCast P i₁ i₂).mpr (hP hi.ne)
    rw [← (cauchyCutWalkEquiv n M hn (hu i₁) (hv i₁)).apply_symm_apply (idWalkCast P i₁),
      ← (cauchyCutWalkEquiv n M hn (hu i₂) (hv i₂)).apply_symm_apply (idWalkCast P i₂)] at hdisj
    exact (cauchyCutoff_nonIntersecting_order hn hi _ _ hdisj).1
  (YoungDiagram.exists_eq_betaNumber_of_strictAnti hanti).choose

private lemma cutYoungDiagram_spec {n M : ℕ} (hn : 1 ≤ n) (hM : n ≤ M + 1)
    (P : TauCeti.PathTuple (cauchyCutoffDigraph n M).AdjHom
      (cauchyCutoffSource n M) (cauchyCutoffTarget n M) 1)
    (hP : TauCeti.IsNonIntersecting P)
    {hu : ∀ i : Fin n, (cauchyCutoffSource n M i).1.2 ≤ (n : ℤ)}
    {hv : ∀ i : Fin n, (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M i).1.2} :
    cutYoungDiagram hn P hP ∈ boundedYoungDiagrams n (M + 1 - n) ∧
      ∀ i : Fin n, (cutYoungDiagram hn P hP).betaNumber n i =
        (((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).1 : ℕ) := by
  let c : Fin n → Fin (M + 1) := fun i ↦
    ((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).1
  have hanti : StrictAnti (fun i : Fin n ↦ (c i : ℕ)) := fun i₁ i₂ hi ↦ by
    have hdisj : TauCeti.AreVertexDisjoint (idWalkCast P i₁) (idWalkCast P i₂) :=
      (areVertexDisjoint_idWalkCast P i₁ i₂).mpr (hP hi.ne)
    rw [← (cauchyCutWalkEquiv n M hn (hu i₁) (hv i₁)).apply_symm_apply (idWalkCast P i₁),
      ← (cauchyCutWalkEquiv n M hn (hu i₂) (hv i₂)).apply_symm_apply (idWalkCast P i₂)] at hdisj
    exact (cauchyCutoff_nonIntersecting_order hn hi _ _ hdisj).1
  have hspec := (YoungDiagram.exists_eq_betaNumber_of_strictAnti hanti).choose_spec
  change (cutYoungDiagram hn P hP).colLen 0 ≤ n ∧
    ∀ i : Fin n, (cutYoungDiagram hn P hP).betaNumber n i = (c i : ℕ) at hspec
  refine ⟨mem_boundedYoungDiagrams.mpr ⟨hspec.1, ?_⟩, hspec.2⟩
  have h0 := hspec.2 ⟨0, hn⟩
  rw [YoungDiagram.betaNumber_def] at h0
  have hlt := (c ⟨0, hn⟩).isLt
  dsimp only at h0
  omega

private lemma det_cauchyCutoffPathWeightSum_eq_sum_youngDiagram_pos {R : Type*} [CommRing R]
    {n M : ℕ} (hn : 1 ≤ n) (hM : n ≤ M + 1) (x y : ℤ → R)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0)
    (hy : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → y k = 0) :
    (Matrix.of fun i j : Fin n ↦ cauchyCutoffPathWeightSum n M x y
        (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j)).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x ((i : ℤ) + 1) - x ((j : ℤ) + 1))) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y ((i : ℤ) + 1) - y ((j : ℤ) + 1))) *
        ∑ μ ∈ boundedYoungDiagrams n (M + 1 - n),
          MvPolynomial.aeval (fun i : Fin n ↦ x ((i : ℤ) + 1))
              (TauCeti.diagramSchurPoly n R μ) *
            MvPolynomial.aeval (fun j : Fin n ↦ y ((j : ℤ) + 1))
              (TauCeti.diagramSchurPoly n R μ) := by
  classical
  have hQ := Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cauchyCutoffDigraph n M)
  let bBox : ℤ × ℤ := ((M : ℤ) + 1, (n : ℤ))
  have hBox := Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph (1, 1) bBox)
  let boxSrc : Fin n → ℤ × ℤ := fun i ↦ (1, (i : ℤ) + 1)
  let boxTgt : YoungDiagram → Fin n → ℤ × ℤ :=
    fun μ j ↦ ((μ.betaNumber n j : ℤ) + 1, (n : ℤ))
  have hboxSrc : ∀ i : Fin n, boxSrc i ∈ latticeBox (1, 1) bBox := fun i ↦ by
    have := i.isLt; rw [mem_latticeBox]; dsimp only [boxSrc, bBox]; omega
  have hboxTgt : ∀ {μ : YoungDiagram}, μ ∈ boundedYoungDiagrams n (M + 1 - n) →
      ∀ j : Fin n, boxTgt μ j ∈ latticeBox (1, 1) bBox := fun {μ} hμ j ↦ by
    have hj := j.isLt
    have hr := (μ.rowLen_anti 0 j (Nat.zero_le _)).trans (mem_boundedYoungDiagrams.mp hμ).2
    rw [mem_latticeBox]
    dsimp only [boxTgt, bBox]
    rw [YoungDiagram.betaNumber_def]
    omega
  let boxSrc' : Fin n → ↥(latticeBox (1, 1) bBox : Set (ℤ × ℤ)) := fun i ↦ ⟨boxSrc i, hboxSrc i⟩
  let boxTgt' : ↥(boundedYoungDiagrams n (M + 1 - n)) →
      Fin n → ↥(latticeBox (1, 1) bBox : Set (ℤ × ℤ)) :=
    fun μ j ↦ ⟨boxTgt μ.1 j, hboxTgt μ.2 j⟩
  have hu : ∀ i : Fin n, (cauchyCutoffSource n M i).1.2 ≤ (n : ℤ) := fun i ↦ by
    have := i.isLt; simp; omega
  have hv : ∀ i : Fin n, (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M i).1.2 := fun i ↦ by
    have := i.isLt; simp; omega
  let cOf : ↥(boundedYoungDiagrams n (M + 1 - n)) → Fin n → Fin (M + 1) :=
    fun μ i ↦ ⟨μ.1.betaNumber n i, by
      have hi := i.isLt
      have hr := (μ.1.rowLen_anti 0 i (Nat.zero_le _)).trans (mem_boundedYoungDiagrams.mp μ.2).2
      rw [YoungDiagram.betaNumber_def]; omega⟩
  have hlo : ∀ μ i, (cutLowerVertex n M hn (cOf μ i)).1.2 ≤ (n : ℤ) := fun _ _ ↦ by
    rw [cutLowerVertex_coe]
  have hup : ∀ μ i, (n : ℤ) + 1 ≤ (cutUpperVertex n M hn (cOf μ i)).1.2 := fun _ _ ↦ by
    rw [cutUpperVertex_coe]
  have hs_low : ∀ i : Fin n, (cauchyCutoffSource n M i).1 = boxSrc i := fun _ ↦ rfl
  have ht_low : ∀ μ i, (cutLowerVertex n M hn (cOf μ i)).1 = boxTgt μ.1 i := fun μ i ↦ by
    simp only [cutLowerVertex_coe, boxTgt, cOf]
  have hs_up : ∀ i : Fin n, reflectPoint n (cauchyCutoffTarget n M i).1 = boxSrc i := fun i ↦ by
    have := i.isLt; simp only [cauchyCutoffTarget_coe, reflectPoint_def, boxSrc]; ext <;> omega
  have ht_up : ∀ μ i, reflectPoint n (cutUpperVertex n M hn (cOf μ i)).1 = boxTgt μ.1 i :=
    fun μ i ↦ by
      simp only [cutUpperVertex_coe, reflectPoint_def, boxTgt, cOf]; ext <;> omega
  let hequiv_low : ∀ μ i,
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
        (cauchyCutoffSource n M i) (cutLowerVertex n M hn (cOf μ i)) ≃
      TauCeti.ArrowWalk (latticeBoxDigraph (1, 1) bBox).AdjHom (boxSrc' i) (boxTgt' μ i) :=
    fun μ i ↦ (lowerWalkEquivLattice (hlo μ i)).trans
      ((Equiv.cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
          (hs_low i) (ht_low μ i))).trans
        (latticeWalkEquivBox (1, 1) bBox (hboxSrc i) (hboxTgt μ.2 i)))
  let hequiv_up : ∀ μ i,
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
        (cutUpperVertex n M hn (cOf μ i)) (cauchyCutoffTarget n M i) ≃
      TauCeti.ArrowWalk (latticeBoxDigraph (1, 1) bBox).AdjHom (boxSrc' i) (boxTgt' μ i) :=
    fun μ i ↦ (upperWalkEquivLattice (hup μ i)).trans
      ((Equiv.cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
          (hs_up i) (ht_up μ i))).trans
        (latticeWalkEquivBox (1, 1) bBox (hboxSrc i) (hboxTgt μ.2 i)))
  have hwt_low : ∀ (μ : ↥(boundedYoungDiagrams n (M + 1 - n))) (i : Fin n) (p),
      TauCeti.pathWeight (fun a b _ ↦ mainWeight x a.1 b.1) (hequiv_low μ i p) =
        TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) p := fun μ i p ↦ by
    dsimp only [hequiv_low, Equiv.trans_apply, Equiv.cast_apply]
    rw [pathWeight_latticeWalkEquivBox]
    have hcast : ∀ {a a' b b' : ℤ × ℤ} (ha : a = a') (hb : b = b')
        (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b),
        TauCeti.pathWeight (fun u v _ ↦ mainWeight x u v)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha hb) q) =
          TauCeti.pathWeight (fun u v _ ↦ mainWeight x u v) q := by
      rintro _ _ _ _ rfl rfl q; rfl
    rw [hcast (hs_low i) (ht_low μ i)]
    exact pathWeight_lowerWalkEquivLattice x y (hlo μ i) p
  have hwt_up : ∀ (μ : ↥(boundedYoungDiagrams n (M + 1 - n))) (i : Fin n) (p),
      TauCeti.pathWeight (fun a b _ ↦ mainWeight y a.1 b.1) (hequiv_up μ i p) =
        TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) p := fun μ i p ↦ by
    dsimp only [hequiv_up, Equiv.trans_apply, Equiv.cast_apply]
    rw [pathWeight_latticeWalkEquivBox]
    have hcast : ∀ {a a' b b' : ℤ × ℤ} (ha : a = a') (hb : b = b')
        (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b),
        TauCeti.pathWeight (fun u v _ ↦ mainWeight y u v)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha hb) q) =
          TauCeti.pathWeight (fun u v _ ↦ mainWeight y u v) q := by
      rintro _ _ _ _ rfl rfl q; rfl
    rw [hcast (hs_up i) (ht_up μ i)]
    exact pathWeight_upperWalkEquivLattice x y (hup μ i) p
  have hdisj_low : ∀ (μ : ↥(boundedYoungDiagrams n (M + 1 - n))) {i₁ i₂ : Fin n} (p₁ p₂),
      TauCeti.AreVertexDisjoint (hequiv_low μ i₁ p₁) (hequiv_low μ i₂ p₂) ↔
        TauCeti.AreVertexDisjoint p₁ p₂ := fun μ i₁ i₂ p₁ p₂ ↦ by
    dsimp only [hequiv_low, Equiv.trans_apply, Equiv.cast_apply]
    rw [areVertexDisjoint_latticeWalkEquivBox_iff]
    have hcast : ∀ {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' : ℤ × ℤ}
        (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
        (q₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₁ b₁)
        (q₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₂ b₂),
        TauCeti.AreVertexDisjoint
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₁ hb₁) q₁)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₂ hb₂) q₂) ↔
          TauCeti.AreVertexDisjoint q₁ q₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
    rw [hcast (hs_low i₁) (ht_low μ i₁) (hs_low i₂) (ht_low μ i₂)]
    exact areVertexDisjoint_lowerWalkEquivLattice_iff (hlo μ i₁) (hlo μ i₂) p₁ p₂
  have hdisj_up : ∀ (μ : ↥(boundedYoungDiagrams n (M + 1 - n))) {i₁ i₂ : Fin n} (p₁ p₂),
      TauCeti.AreVertexDisjoint (hequiv_up μ i₁ p₁) (hequiv_up μ i₂ p₂) ↔
        TauCeti.AreVertexDisjoint p₁ p₂ := fun μ i₁ i₂ p₁ p₂ ↦ by
    dsimp only [hequiv_up, Equiv.trans_apply, Equiv.cast_apply]
    rw [areVertexDisjoint_latticeWalkEquivBox_iff]
    have hcast : ∀ {a₁ a₁' b₁ b₁' a₂ a₂' b₂ b₂' : ℤ × ℤ}
        (ha₁ : a₁ = a₁') (hb₁ : b₁ = b₁') (ha₂ : a₂ = a₂') (hb₂ : b₂ = b₂')
        (q₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₁ b₁)
        (q₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom a₂ b₂),
        TauCeti.AreVertexDisjoint
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₁ hb₁) q₁)
          (cast (congrArg₂ (fun a b ↦ TauCeti.ArrowWalk latticeDigraph.AdjHom a b) ha₂ hb₂) q₂) ↔
          TauCeti.AreVertexDisjoint q₁ q₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
    rw [hcast (hs_up i₁) (ht_up μ i₁) (hs_up i₂) (ht_up μ i₂)]
    exact areVertexDisjoint_upperWalkEquivLattice_iff (hup μ i₁) (hup μ i₂) p₁ p₂
  let TgtSet : Finset (Σ μ : ↥(boundedYoungDiagrams n (M + 1 - n)),
      TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1 ×
      TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1) :=
    Finset.univ.sigma fun μ ↦
      TauCeti.nonIntersectingFinset hBox boxSrc' (boxTgt' μ) 1 ×ˢ
        TauCeti.nonIntersectingFinset hBox boxSrc' (boxTgt' μ) 1
  let φ : ∀ P ∈ TauCeti.nonIntersectingFinset hQ
        (cauchyCutoffSource n M) (cauchyCutoffTarget n M) 1,
      Σ μ : ↥(boundedYoungDiagrams n (M + 1 - n)),
        TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1 ×
        TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1 :=
    fun P hP ↦
      have hP' := (TauCeti.mem_nonIntersectingFinset hQ).mp hP
      let hspec := cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)
      let μ : ↥(boundedYoungDiagrams n (M + 1 - n)) := ⟨cutYoungDiagram hn P hP', hspec.1⟩
      have hc : ∀ i : Fin n,
          ((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).1 = cOf μ i :=
        fun i ↦ Fin.ext (hspec.2 i).symm
      ⟨μ,
        (mkIdPathTuple fun i ↦ hequiv_low μ i (walkCast rfl
            (congrArg (cutLowerVertex n M hn) (hc i))
            ((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).2.1),
         mkIdPathTuple fun i ↦ hequiv_up μ i (walkCast
            (congrArg (cutUpperVertex n M hn) (hc i)) rfl
            ((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).2.2))⟩
  let ψ : (Σ μ : ↥(boundedYoungDiagrams n (M + 1 - n)),
        TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1 ×
        TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1) →
      TauCeti.PathTuple (cauchyCutoffDigraph n M).AdjHom
        (cauchyCutoffSource n M) (cauchyCutoffTarget n M) 1 :=
    fun ⟨μ, Q₁, Q₂⟩ ↦ mkIdPathTuple fun i ↦ cauchyCutWalkEquiv n M hn (hu i) (hv i)
      ⟨cOf μ i, ((hequiv_low μ i).symm (idWalkCast Q₁ i),
        (hequiv_up μ i).symm (idWalkCast Q₂ i))⟩
  have hcut_sum :
      (∑ P ∈ TauCeti.nonIntersectingFinset hQ (cauchyCutoffSource n M) (cauchyCutoffTarget n M) 1,
          TauCeti.pathTupleWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) P) =
        ∑ μ : ↥(boundedYoungDiagrams n (M + 1 - n)),
          (∑ Q₁ ∈ TauCeti.nonIntersectingFinset hBox boxSrc' (boxTgt' μ) 1,
              TauCeti.pathTupleWeight (fun a b _ ↦ mainWeight x a.1 b.1) Q₁) *
            (∑ Q₂ ∈ TauCeti.nonIntersectingFinset hBox boxSrc' (boxTgt' μ) 1,
              TauCeti.pathTupleWeight (fun a b _ ↦ mainWeight y a.1 b.1) Q₂) := by
    have hbij :
        (∑ P ∈ TauCeti.nonIntersectingFinset hQ (cauchyCutoffSource n M) (cauchyCutoffTarget n M) 1,
            TauCeti.pathTupleWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) P) =
          ∑ x_pair ∈ TgtSet,
            TauCeti.pathTupleWeight (fun a b _ ↦ mainWeight x a.1 b.1) x_pair.2.1 *
              TauCeti.pathTupleWeight (fun a b _ ↦ mainWeight y a.1 b.1) x_pair.2.2 := by
      refine Finset.sum_bij φ ?_ ?_ ?_ ?_
      · intro P hP
        have hP' := (TauCeti.mem_nonIntersectingFinset hQ).mp hP
        dsimp only [φ, TgtSet]
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨(TauCeti.mem_nonIntersectingFinset hBox).mpr fun {i₁ i₂} hne ↦ ?_,
           (TauCeti.mem_nonIntersectingFinset hBox).mpr fun {i₁ i₂} hne ↦ ?_⟩⟩
        · dsimp only
          rw [areVertexDisjoint_mkIdPathTuple, hdisj_low]
          let μ : ↥(boundedYoungDiagrams n (M + 1 - n)) :=
            ⟨cutYoungDiagram hn P hP',
              (cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)).1⟩
          have hc₁ : ((cauchyCutWalkEquiv n M hn (hu i₁) (hv i₁)).symm
              (idWalkCast P i₁)).1 = cOf μ i₁ :=
            Fin.ext ((cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)).2 i₁).symm
          have hc₂ : ((cauchyCutWalkEquiv n M hn (hu i₂) (hv i₂)).symm
              (idWalkCast P i₂)).1 = cOf μ i₂ :=
            Fin.ext ((cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)).2 i₂).symm
          rw [areVertexDisjoint_walkCast rfl (congrArg (cutLowerVertex n M hn) hc₁)
            rfl (congrArg (cutLowerVertex n M hn) hc₂)]
          have hdisj : TauCeti.AreVertexDisjoint (idWalkCast P i₁) (idWalkCast P i₂) :=
            (areVertexDisjoint_idWalkCast P i₁ i₂).mpr (hP' hne)
          rw [← (cauchyCutWalkEquiv n M hn (hu i₁) (hv i₁)).apply_symm_apply (idWalkCast P i₁),
            ← (cauchyCutWalkEquiv n M hn (hu i₂) (hv i₂)).apply_symm_apply (idWalkCast P i₂),
            areVertexDisjoint_cauchyCutWalkEquiv_iff] at hdisj
          exact hdisj.1
        · dsimp only
          rw [areVertexDisjoint_mkIdPathTuple, hdisj_up]
          let μ : ↥(boundedYoungDiagrams n (M + 1 - n)) :=
            ⟨cutYoungDiagram hn P hP',
              (cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)).1⟩
          have hc₁ : ((cauchyCutWalkEquiv n M hn (hu i₁) (hv i₁)).symm
              (idWalkCast P i₁)).1 = cOf μ i₁ :=
            Fin.ext ((cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)).2 i₁).symm
          have hc₂ : ((cauchyCutWalkEquiv n M hn (hu i₂) (hv i₂)).symm
              (idWalkCast P i₂)).1 = cOf μ i₂ :=
            Fin.ext ((cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)).2 i₂).symm
          rw [areVertexDisjoint_walkCast (congrArg (cutUpperVertex n M hn) hc₁) rfl
            (congrArg (cutUpperVertex n M hn) hc₂) rfl]
          have hdisj : TauCeti.AreVertexDisjoint (idWalkCast P i₁) (idWalkCast P i₂) :=
            (areVertexDisjoint_idWalkCast P i₁ i₂).mpr (hP' hne)
          rw [← (cauchyCutWalkEquiv n M hn (hu i₁) (hv i₁)).apply_symm_apply (idWalkCast P i₁),
            ← (cauchyCutWalkEquiv n M hn (hu i₂) (hv i₂)).apply_symm_apply (idWalkCast P i₂),
            areVertexDisjoint_cauchyCutWalkEquiv_iff] at hdisj
          exact hdisj.2
      · intro P₁ hP₁ P₂ hP₂ heq
        have hP₁' := (TauCeti.mem_nonIntersectingFinset hQ).mp hP₁
        have hP₂' := (TauCeti.mem_nonIntersectingFinset hQ).mp hP₂
        have hμ_eq : (⟨cutYoungDiagram hn P₁ hP₁',
              (cutYoungDiagram_spec hn hM P₁ hP₁' (hu := hu) (hv := hv)).1⟩ :
              ↥(boundedYoungDiagrams n (M + 1 - n))) =
            ⟨cutYoungDiagram hn P₂ hP₂',
              (cutYoungDiagram_spec hn hM P₂ hP₂' (hu := hu) (hv := hv)).1⟩ :=
          congrArg Sigma.fst heq
        have haux :
            ∀ {m₁ m₂ : ↥(boundedYoungDiagrams n (M + 1 - n))} (hm : m₁ = m₂)
              {s₁ s₂ : ∀ i : Fin n, Σ c : Fin (M + 1),
                TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
                  (cauchyCutoffSource n M i) (cutLowerVertex n M hn c) ×
                TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
                  (cutUpperVertex n M hn c) (cauchyCutoffTarget n M i)}
              (hc₁ : ∀ i, (s₁ i).1 = cOf m₁ i) (hc₂ : ∀ i, (s₂ i).1 = cOf m₂ i),
              (⟨m₁, (mkIdPathTuple fun i ↦ hequiv_low m₁ i (walkCast rfl
                    (congrArg (cutLowerVertex n M hn) (hc₁ i)) (s₁ i).2.1),
                  mkIdPathTuple fun i ↦ hequiv_up m₁ i (walkCast
                    (congrArg (cutUpperVertex n M hn) (hc₁ i)) rfl (s₁ i).2.2))⟩ :
                Σ μ : ↥(boundedYoungDiagrams n (M + 1 - n)),
                  TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1 ×
                  TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) 1) =
              ⟨m₂, (mkIdPathTuple fun i ↦ hequiv_low m₂ i (walkCast rfl
                    (congrArg (cutLowerVertex n M hn) (hc₂ i)) (s₂ i).2.1),
                  mkIdPathTuple fun i ↦ hequiv_up m₂ i (walkCast
                    (congrArg (cutUpperVertex n M hn) (hc₂ i)) rfl (s₂ i).2.2))⟩ →
              ∀ i, s₁ i = s₂ i := by
          intro m₁ m₂ hm
          subst hm
          intro s₁ s₂ hc₁ hc₂ hs_eq i
          have hpair := eq_of_heq (Sigma.mk.inj_iff.mp hs_eq).2
          have hfst :
              (fun i ↦ hequiv_low m₁ i (walkCast rfl
                (congrArg (cutLowerVertex n M hn) (hc₁ i)) (s₁ i).2.1)) =
              (fun i ↦ hequiv_low m₁ i (walkCast rfl
                (congrArg (cutLowerVertex n M hn) (hc₂ i)) (s₂ i).2.1)) :=
            mkIdPathTuple_injective (Prod.mk.inj hpair).1
          have hsnd :
              (fun i ↦ hequiv_up m₁ i (walkCast
                (congrArg (cutUpperVertex n M hn) (hc₁ i)) rfl (s₁ i).2.2)) =
              (fun i ↦ hequiv_up m₁ i (walkCast
                (congrArg (cutUpperVertex n M hn) (hc₂ i)) rfl (s₂ i).2.2)) :=
            mkIdPathTuple_injective (Prod.mk.inj hpair).2
          exact cauchyCutSigma_eq (hc₁ i) (hc₂ i)
            ((hequiv_low m₁ i).injective (congrFun hfst i))
            ((hequiv_up m₁ i).injective (congrFun hsnd i))
        have hs_eq := haux hμ_eq
          (fun i ↦ Fin.ext ((cutYoungDiagram_spec hn hM P₁ hP₁' (hu := hu) (hv := hv)).2 i).symm)
          (fun i ↦ Fin.ext ((cutYoungDiagram_spec hn hM P₂ hP₂' (hu := hu) (hv := hv)).2 i).symm)
          heq
        exact idWalkCast_injective fun i ↦ by
          rw [← (cauchyCutWalkEquiv n M hn (hu i) (hv i)).apply_symm_apply (idWalkCast P₁ i),
            ← (cauchyCutWalkEquiv n M hn (hu i) (hv i)).apply_symm_apply (idWalkCast P₂ i),
            hs_eq i]
      · rintro ⟨μ, Q₁, Q₂⟩ hx_mem
        dsimp only [TgtSet] at hx_mem
        rw [Finset.mem_sigma, Finset.mem_product, TauCeti.mem_nonIntersectingFinset,
          TauCeti.mem_nonIntersectingFinset] at hx_mem
        have hψ_non : TauCeti.IsNonIntersecting (ψ ⟨μ, Q₁, Q₂⟩) := by
          intro i₁ i₂ hne
          dsimp only [ψ]
          rw [areVertexDisjoint_mkIdPathTuple, areVertexDisjoint_cauchyCutWalkEquiv_iff]
          refine ⟨?_, ?_⟩
          · rw [← hdisj_low μ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              areVertexDisjoint_idWalkCast]
            exact hx_mem.2.1 hne
          · rw [← hdisj_up μ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              areVertexDisjoint_idWalkCast]
            exact hx_mem.2.2 hne
        have hs_ψ : ∀ i : Fin n,
            (cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast (ψ ⟨μ, Q₁, Q₂⟩) i) =
              ⟨cOf μ i, ((hequiv_low μ i).symm (idWalkCast Q₁ i),
                (hequiv_up μ i).symm (idWalkCast Q₂ i))⟩ := fun i ↦ by
          dsimp only [ψ]
          rw [idWalkCast_mkIdPathTuple, Equiv.symm_apply_apply]
        have hμ_eq :
            (⟨cutYoungDiagram hn (ψ ⟨μ, Q₁, Q₂⟩) hψ_non,
              (cutYoungDiagram_spec hn hM (ψ ⟨μ, Q₁, Q₂⟩) hψ_non (hu := hu) (hv := hv)).1⟩ :
                ↥(boundedYoungDiagrams n (M + 1 - n))) = μ := Subtype.ext <| by
          refine YoungDiagram.eq_of_betaNumber_eq
            (mem_boundedYoungDiagrams.mp
              (cutYoungDiagram_spec hn hM (ψ ⟨μ, Q₁, Q₂⟩) hψ_non (hu := hu) (hv := hv)).1).1
            (mem_boundedYoungDiagrams.mp μ.2).1 fun i hi ↦ ?_
          have h1 := (cutYoungDiagram_spec hn hM (ψ ⟨μ, Q₁, Q₂⟩) hψ_non (hu := hu) (hv := hv)).2
            ⟨i, hi⟩
          rw [hs_ψ ⟨i, hi⟩] at h1
          exact h1
        have hφψ : φ (ψ ⟨μ, Q₁, Q₂⟩) ((TauCeti.mem_nonIntersectingFinset hQ).mpr hψ_non) =
            ⟨μ, Q₁, Q₂⟩ := by
          have hsig : ∀ {m₁ m₂ : ↥(boundedYoungDiagrams n (M + 1 - n))}
              {Q₁' Q₂' : TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom
                boxSrc' (boxTgt' m₂) 1}
              {s : ∀ i : Fin n, Σ c : Fin (M + 1),
                TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
                  (cauchyCutoffSource n M i) (cutLowerVertex n M hn c) ×
                TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
                  (cutUpperVertex n M hn c) (cauchyCutoffTarget n M i)}
              (hm : m₁ = m₂) (hc : ∀ i, (s i).1 = cOf m₁ i)
              (hs : ∀ i, s i = ⟨cOf m₂ i,
                ((hequiv_low m₂ i).symm (idWalkCast Q₁' i),
                  (hequiv_up m₂ i).symm (idWalkCast Q₂' i))⟩),
              (⟨m₁, (mkIdPathTuple fun i ↦ hequiv_low m₁ i (walkCast rfl
                    (congrArg (cutLowerVertex n M hn) (hc i)) (s i).2.1),
                  mkIdPathTuple fun i ↦ hequiv_up m₁ i (walkCast
                    (congrArg (cutUpperVertex n M hn) (hc i)) rfl (s i).2.2))⟩ :
                Σ ν : ↥(boundedYoungDiagrams n (M + 1 - n)),
                  TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' ν) 1 ×
                  TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' ν) 1) =
              ⟨m₂, Q₁', Q₂'⟩ := by
            intro m₁ m₂ Q₁' Q₂' s hm
            subst hm
            intro hc hs
            congr 1
            rw [Prod.ext_iff]
            dsimp only
            refine ⟨?_, ?_⟩
            · refine (congrArg mkIdPathTuple (funext fun i ↦ ?_)).trans
                (mkIdPathTuple_idWalkCast Q₁')
              rw [cutLower_of_sigma_eq (hc i) (hs i), Equiv.apply_symm_apply]
            · refine (congrArg mkIdPathTuple (funext fun i ↦ ?_)).trans
                (mkIdPathTuple_idWalkCast Q₂')
              rw [cutUpper_of_sigma_eq (hc i) (hs i), Equiv.apply_symm_apply]
          exact hsig hμ_eq
            (fun i ↦ Fin.ext
              ((cutYoungDiagram_spec hn hM (ψ ⟨μ, Q₁, Q₂⟩) hψ_non (hu := hu) (hv := hv)).2 i).symm)
            hs_ψ
        exact ⟨ψ ⟨μ, Q₁, Q₂⟩, (TauCeti.mem_nonIntersectingFinset hQ).mpr hψ_non, hφψ⟩
      · intro P hP
        have hP' := (TauCeti.mem_nonIntersectingFinset hQ).mp hP
        let hspec := cutYoungDiagram_spec hn hM P hP' (hu := hu) (hv := hv)
        let μ : ↥(boundedYoungDiagrams n (M + 1 - n)) := ⟨cutYoungDiagram hn P hP', hspec.1⟩
        have hc : ∀ i : Fin n,
            ((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).1 = cOf μ i :=
          fun i ↦ Fin.ext (hspec.2 i).symm
        dsimp only [φ]
        rw [TauCeti.pathTupleWeight_def, TauCeti.pathTupleWeight_def, TauCeti.pathTupleWeight_def,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [pathWeight_mkIdPathTuple, pathWeight_mkIdPathTuple,
          ← pathWeight_idWalkCast (fun a b _ ↦ cauchyWeight n x y a.1 b.1) P i]
        conv_lhs =>
          rw [← (cauchyCutWalkEquiv n M hn (hu i) (hv i)).apply_symm_apply (idWalkCast P i),
            pathWeight_cauchyCutWalkEquiv hn x y (hu i) (hv i)]
        rw [hwt_low μ i _, hwt_up μ i _,
          pathWeight_walkCast (fun a b _ ↦ cauchyWeight n x y a.1 b.1)
            rfl (congrArg (cutLowerVertex n M hn) (hc i)),
          pathWeight_walkCast (fun a b _ ↦ cauchyWeight n x y a.1 b.1)
            (congrArg (cutUpperVertex n M hn) (hc i)) rfl]
    rw [hbij]
    dsimp only [TgtSet]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_product, Finset.sum_mul_sum]
  have hord : ∀ (μ : ↥(boundedYoungDiagrams n (M + 1 - n))) (τ : Equiv.Perm (Fin n)), τ ≠ 1 →
      ∀ Q : TauCeti.PathTuple (latticeBoxDigraph (1, 1) bBox).AdjHom boxSrc' (boxTgt' μ) τ,
        ¬ TauCeti.IsNonIntersecting Q := fun μ τ hτ Q hQnon ↦ by
    have hex : ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ τ i₂ < τ i₁ := by
      by_contra hall; push Not at hall
      have hmon : Monotone τ := fun a b hab ↦
        hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (hall a b)
      have hs := hmon.strictMono_of_injective τ.injective
      have hsum : ∑ i : Fin n, (τ i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
        Fintype.sum_equiv τ _ _ fun _ ↦ rfl
      have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun i : Fin n ↦ (i : ℕ)) (g := fun i : Fin n ↦ (τ i : ℕ))
        fun i _ ↦ Fin.le_def.mp (hs.id_le i)).mp hsum.symm
      exact hτ (Equiv.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)
    obtain ⟨i₁, i₂, hi, hinv⟩ := hex
    let q₁ := (latticeWalkEquivBox (1, 1) bBox (hboxSrc i₁) (hboxTgt μ.2 (τ i₁))).symm (Q i₁)
    let q₂ := (latticeWalkEquivBox (1, 1) bBox (hboxSrc i₂) (hboxTgt μ.2 (τ i₂))).symm (Q i₂)
    have hdisj : TauCeti.AreVertexDisjoint q₁ q₂ := by
      rw [← areVertexDisjoint_latticeWalkEquivBox_iff (1, 1) bBox
        (hboxSrc i₁) (hboxTgt μ.2 (τ i₁)) (hboxSrc i₂) (hboxTgt μ.2 (τ i₂)),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hQnon hi.ne
    have hbeta := μ.1.strictAnti_betaNumber n hinv
    dsimp only at hbeta
    have hi2 := i₂.isLt
    exact not_areVertexDisjoint_of_cross_left_top q₁ q₂
      (by dsimp [boxSrc]) (by dsimp [boxSrc]; omega)
      (by dsimp [boxTgt]; omega) (by dsimp [boxTgt]) (by dsimp [boxSrc, boxTgt]; omega) hdisj
  have hlgv_half : ∀ (w : ℤ → R) (hw : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → w k = 0)
      (μ : ↥(boundedYoungDiagrams n (M + 1 - n))),
      (∑ Q ∈ TauCeti.nonIntersectingFinset hBox boxSrc' (boxTgt' μ) 1,
          TauCeti.pathTupleWeight (fun a b _ ↦ mainWeight w a.1 b.1) Q) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w ((i : ℤ) + 1) - w ((j : ℤ) + 1))) *
          MvPolynomial.aeval (fun i : Fin n ↦ w ((i : ℤ) + 1))
            (TauCeti.diagramSchurPoly n R μ.1) := fun w hw μ ↦ by
    rw [← det_latticePathWeightSum_eq_sum_nonIntersecting_id (mainWeight w) boxSrc (boxTgt μ.1)
        hboxSrc (hboxTgt μ.2) (hord μ)]
    have hmat :
        (Matrix.of fun i j : Fin n ↦
            latticePathWeightSum (mainWeight w) (boxSrc i) (boxTgt μ.1 j)) =
          Matrix.of fun i j : Fin n ↦ w ((i : ℤ) + 1) ^ μ.1.betaNumber n j := by
      ext i j
      simp only [Matrix.of_apply, boxSrc, boxTgt]
      exact latticePathWeightSum_mainWeight_one_t_nat_eq_pow w (μ.1.betaNumber n j)
        (by have := i.isLt; omega) hw
    rw [hmat]
    exact det_pow_betaNumber_eq_vandermonde_mul_schur (fun i : Fin n ↦ w ((i : ℤ) + 1))
      μ.1 (mem_boundedYoungDiagrams.mp μ.2).1
  rw [det_cauchyCutoffPathWeightSum_eq_sum_nonIntersecting, hcut_sum]
  simp_rw [hlgv_half x hx, hlgv_half y hy]
  rw [← Finset.sum_coe_sort (boundedYoungDiagrams n (M + 1 - n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ by ring

/-- **Cutoff LGV Young-diagram factorization**: when `x k = 0` and `y k = 0` for `k ≥ n + 1`, the
cutoff path-weight determinant evaluated via the LGV cut along `y = n + 1/2` equals
`(∏_{i < j} (x_i - x_j)) * (∏_{i < j} (y_i - y_j)) * ∑_{μ ⊆ n × (M + 1 - n)} s_μ(x) s_μ(y)`
for `n ≤ M + 1` (and `0` otherwise). -/
theorem det_cauchyCutoffPathWeightSum_eq_sum_youngDiagram {R : Type*} [CommRing R]
    (n M : ℕ) (x y : ℤ → R)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) (hy : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → y k = 0) :
    (Matrix.of fun i j : Fin n ↦ cauchyCutoffPathWeightSum n M x y
        (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j)).det =
      if n ≤ M + 1 then
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x ((i : ℤ) + 1) - x ((j : ℤ) + 1))) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y ((i : ℤ) + 1) - y ((j : ℤ) + 1))) *
          ∑ μ ∈ boundedYoungDiagrams n (M + 1 - n),
            MvPolynomial.aeval (fun i : Fin n ↦ x ((i : ℤ) + 1)) (TauCeti.diagramSchurPoly n R μ) *
              MvPolynomial.aeval (fun j : Fin n ↦ y ((j : ℤ) + 1))
                (TauCeti.diagramSchurPoly n R μ)
      else 0 := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.zero_le, ↓reduceIte, Matrix.det_isEmpty, Fin.prod_univ_zero, mul_one]
    have hbot : boundedYoungDiagrams 0 (M + 1 - 0) = {⊥} := by
      ext μ
      rw [Finset.mem_singleton, mem_boundedYoungDiagrams]
      refine ⟨fun ⟨hcol, _⟩ ↦ YoungDiagram.eq_of_betaNumber_eq hcol (by simp) fun _ hi ↦
          absurd hi (Nat.not_lt_zero _),
        fun h ↦ h ▸ ⟨by simp, by simp⟩⟩
    rw [hbot, Finset.sum_singleton, TauCeti.diagramSchurPoly_bot]
    simp only [map_one, mul_one]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  split_ifs with hM
  · exact det_cauchyCutoffPathWeightSum_eq_sum_youngDiagram_pos hn hM x y hx hy
  · rw [det_cauchyCutoffPathWeightSum_eq_sum_nonIntersecting]
    refine Finset.sum_eq_zero fun P hP ↦ False.elim (hM ?_)
    have hQ := Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cauchyCutoffDigraph n M)
    have hP' := (TauCeti.mem_nonIntersectingFinset hQ).mp hP
    have hu : ∀ i : Fin n, (cauchyCutoffSource n M i).1.2 ≤ (n : ℤ) := fun i ↦ by
      have := i.isLt; simp; omega
    have hv : ∀ i : Fin n, (n : ℤ) + 1 ≤ (cauchyCutoffTarget n M i).1.2 := fun i ↦ by
      have := i.isLt; simp; omega
    let c : Fin n → Fin (M + 1) := fun i ↦
      ((cauchyCutWalkEquiv n M hn (hu i) (hv i)).symm (idWalkCast P i)).1
    have hanti : StrictAnti c := fun i₁ i₂ hi ↦ by
      have hdisj : TauCeti.AreVertexDisjoint (idWalkCast P i₁) (idWalkCast P i₂) :=
        (areVertexDisjoint_idWalkCast P i₁ i₂).mpr (hP' hi.ne)
      rw [← (cauchyCutWalkEquiv n M hn (hu i₁) (hv i₁)).apply_symm_apply (idWalkCast P i₁),
        ← (cauchyCutWalkEquiv n M hn (hu i₂) (hv i₂)).apply_symm_apply (idWalkCast P i₂)] at hdisj
      exact (cauchyCutoff_nonIntersecting_order hn hi _ _ hdisj).1
    simpa using Fintype.card_le_of_injective c hanti.injective

end CutoffLGV

/-! ### Theorem : Power-series Cauchy identity and Cauchy determinant -/

section CauchyIdentity

private lemma rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [show μ.rowLen 0 = (μ.row 0).card by
    rw [YoungDiagram.row_eq_prod, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_range]]
  exact Finset.card_le_card fun _ hc ↦
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_row_iff.mp hc).1

private lemma aeval_schurPoly_eq_diagram {R : Type*} [CommRing R] {n d : ℕ}
    (u : Fin n → R) (ν : d.Partition) :
    MvPolynomial.aeval u (TauCeti.schurPoly (Fin n) R ν) =
      MvPolynomial.aeval u (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition ν)) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- **Formal power series LGV Cauchy identity (Theorem )**:
over any commutative ring `R`, the determinant of the formal geometric-series matrix
`(∑_{k ≥ 0} (u_i v_j)^k T^k)` in `PowerSeries R` equals
`(∏_{i < j} (u_i - u_j)) * (∏_{i < j} (v_i - v_j)) * T^{n(n-1)/2} *
  ∑_{d ≥ 0} (∑_{μ ⊢ d} s_μ(u) s_μ(v)) T^d`. -/
theorem det_cauchyPowerSeries_eq_vandermonde_mul_sum_schur {R : Type*} [CommRing R] {n : ℕ}
    (u v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ PowerSeries.mk fun k : ℕ ↦ (u i * v j) ^ k).det =
      PowerSeries.C
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j))) *
        PowerSeries.X ^ n.choose 2 *
        PowerSeries.mk fun d : ℕ ↦
          ∑ μ : d.Partition,
            MvPolynomial.aeval u (TauCeti.schurPoly (Fin n) R μ) *
              MvPolynomial.aeval v (TauCeti.schurPoly (Fin n) R μ) := by
  classical
  ext N; let M : ℕ := N + n
  let xT : ℤ → PowerSeries R := fun k ↦
    if h : 1 ≤ k ∧ k ≤ (n : ℤ) then PowerSeries.C (u ⟨(k - 1).toNat, by omega⟩) * PowerSeries.X
    else 0
  let yT : ℤ → PowerSeries R := fun k ↦
    if h : 1 ≤ k ∧ k ≤ (n : ℤ) then PowerSeries.C (v ⟨(k - 1).toNat, by omega⟩) else 0
  have hx0 : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → xT k = 0 := fun _ _ ↦ dite_eq_right_iff.mpr fun _ ↦ by omega
  have hy0 : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → yT k = 0 := fun _ _ ↦ dite_eq_right_iff.mpr fun _ ↦ by omega
  have hxv : ∀ i : Fin n, xT ((i : ℤ) + 1) = PowerSeries.C (u i) * PowerSeries.X := fun i ↦ by
    have h1 : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (n : ℤ) := by omega
    simp only [xT, h1, and_self, ↓reduceDIte]
    rw [show (⟨(((i : ℤ) + 1) - 1).toNat, by omega⟩ : Fin n) = i from Fin.ext (by simp)]
  have hyv : ∀ j : Fin n, yT ((j : ℤ) + 1) = PowerSeries.C (v j) := fun j ↦ by
    have h1 : 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (n : ℤ) := by omega
    simp only [yT, h1, and_self, ↓reduceDIte]
    rw [show (⟨(((j : ℤ) + 1) - 1).toNat, by omega⟩ : Fin n) = j from Fin.ext (by simp)]
  have hdet_eq :
      PowerSeries.coeff N (Matrix.of fun i j : Fin n ↦ PowerSeries.mk fun k ↦ (u i * v j) ^ k).det =
      PowerSeries.coeff N (Matrix.of fun i j : Fin n ↦ cauchyCutoffPathWeightSum n M xT yT
        (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j)).det := by
    have hentry : ∀ i j : Fin n, ∀ d ≤ N,
        PowerSeries.coeff d (PowerSeries.mk fun k : ℕ ↦ (u i * v j) ^ k) =
          PowerSeries.coeff d (cauchyCutoffPathWeightSum n M xT yT
            (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j)) := fun i j d hd ↦ by
      have hpk : ∀ k : ℕ, (PowerSeries.C (u i) * PowerSeries.X * PowerSeries.C (v j)) ^ k =
          PowerSeries.C ((u i * v j) ^ k) * PowerSeries.X ^ k := fun k ↦ by
        rw [mul_right_comm, ← map_mul, mul_pow, ← map_pow]
      rw [cauchyCutoffPathWeightSum_eq_sum_pow n M xT yT hx0 hy0 i j, hxv i, hyv j,
        PowerSeries.coeff_mk, map_sum, Finset.sum_eq_single d]
      · rw [hpk, PowerSeries.coeff_C_mul_X_pow]; simp
      · intro k _ hkd; rw [hpk, PowerSeries.coeff_C_mul_X_pow]; simp [Ne.symm hkd]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hprod : ∀ (s : Finset (Fin n)) (f g : Fin n → PowerSeries R),
        (∀ a ∈ s, ∀ d ≤ N, PowerSeries.coeff d (f a) = PowerSeries.coeff d (g a)) →
        ∀ d ≤ N, PowerSeries.coeff d (∏ a ∈ s, f a) = PowerSeries.coeff d (∏ a ∈ s, g a) := by
      intro s f g hfg; induction s using Finset.cons_induction with
      | empty => intro _ _; rfl
      | cons a s _ ih =>
        intro d hd
        rw [Finset.prod_cons, Finset.prod_cons, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have := Finset.mem_antidiagonal.mp hp
        rw [hfg a (Finset.mem_cons_self a s) p.1 (by omega),
          ih (fun b hb ↦ hfg b (Finset.mem_cons_of_mem hb)) p.2 (by omega)]
    simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul]
    exact Finset.sum_congr rfl fun σ _ ↦ congrArg _
      (hprod Finset.univ _ _ (fun i _ d hd ↦ hentry (σ i) i d hd) N le_rfl)
  rw [hdet_eq, det_cauchyCutoffPathWeightSum_eq_sum_youngDiagram n M xT yT hx0 hy0,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n ≤ M + 1) h]
  simp_rw [hxv, hyv]
  have hvx : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (PowerSeries.C (u i) * PowerSeries.X - PowerSeries.C (u j) * PowerSeries.X)) =
      PowerSeries.C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
        PowerSeries.X ^ n.choose 2 := by
    simp_rw [show ∀ i j : Fin n, PowerSeries.C (u i) * PowerSeries.X -
        PowerSeries.C (u j) * PowerSeries.X = PowerSeries.C (u i - u j) * PowerSeries.X
      from fun _ _ ↦ by rw [map_sub]; ring,
      Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
    rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
  have hvy : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (PowerSeries.C (v i) - PowerSeries.C (v j))) =
      PowerSeries.C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j)) := by
    simp_rw [← map_sub, ← map_prod]
  have hsc : ∀ (w : Fin n → R) (μ : YoungDiagram),
      MvPolynomial.aeval (fun j : Fin n ↦ PowerSeries.C (w j))
          (TauCeti.diagramSchurPoly n (PowerSeries R) μ) =
        PowerSeries.C (MvPolynomial.aeval w (TauCeti.diagramSchurPoly n R μ)) := fun w μ ↦ by
    rw [← TauCeti.map_diagramSchurPoly (N := n) (μ := μ) (PowerSeries.C : R →+* PowerSeries R)]
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp, MvPolynomial.hom_eval₂, RingHom.comp_id]
  have hsx : ∀ μ : YoungDiagram,
      MvPolynomial.aeval (fun i : Fin n ↦ PowerSeries.C (u i) * PowerSeries.X)
          (TauCeti.diagramSchurPoly n (PowerSeries R) μ) =
        PowerSeries.C (MvPolynomial.aeval u (TauCeti.diagramSchurPoly n R μ)) *
          PowerSeries.X ^ μ.card := fun μ ↦ by
    have h1 := (TauCeti.isHomogeneous_diagramSchurPoly
      (N := n) (R := PowerSeries R) (μ := μ)).eval₂_const_mul
      (algebraMap (PowerSeries R) (PowerSeries R)) (fun i ↦ PowerSeries.C (u i)) PowerSeries.X
    simp only [← MvPolynomial.aeval_def, mul_comm PowerSeries.X _] at h1
    rw [h1, hsc u μ, mul_comm]
  simp_rw [hvx, hvy, hsx, hsc v]
  rw [show PowerSeries.C (∏ i, ∏ j ∈ Finset.Ioi i, (u i - u j)) * PowerSeries.X ^ n.choose 2 *
        PowerSeries.C (∏ i, ∏ j ∈ Finset.Ioi i, (v i - v j)) =
      PowerSeries.C ((∏ i, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
        (∏ i, ∏ j ∈ Finset.Ioi i, (v i - v j))) * PowerSeries.X ^ n.choose 2 by rw [map_mul]; ring,
    mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1; rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hN
  · set d : ℕ := N - n.choose 2
    rw [PowerSeries.coeff_mk, map_sum]
    simp_rw [show ∀ μ : YoungDiagram, PowerSeries.coeff d
          (PowerSeries.C (MvPolynomial.aeval u (TauCeti.diagramSchurPoly n R μ)) *
            PowerSeries.X ^ μ.card *
            PowerSeries.C (MvPolynomial.aeval v (TauCeti.diagramSchurPoly n R μ))) =
        if μ.card = d then MvPolynomial.aeval u (TauCeti.diagramSchurPoly n R μ) *
          MvPolynomial.aeval v (TauCeti.diagramSchurPoly n R μ) else 0 from fun μ ↦ by
      rw [mul_right_comm, ← map_mul, PowerSeries.coeff_C_mul_X_pow]; split_ifs <;> simp_all,
      ← Finset.sum_filter]; symm
    rw [← Finset.sum_filter_of_ne
      (p := fun ν : d.Partition ↦ (YoungDiagram.ofPartition ν).colLen 0 ≤ n) fun ν _ hne ↦ by
        by_contra hgt
        exact hne (by simp [aeval_schurPoly_eq_diagram,
          TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hgt)])]
    refine Finset.sum_bij (fun ν _ ↦ YoungDiagram.ofPartition ν)
      (fun ν hν ↦ ?_) (fun _ _ _ _ heq ↦ YoungDiagram.ofPartition_injective heq)
      (fun μ hμ ↦ ?_) (fun _ _ ↦ by simp only [aeval_schurPoly_eq_diagram])
    · rw [Finset.mem_filter, mem_boundedYoungDiagrams]
      have hrc := rowLen_zero_le_card (YoungDiagram.ofPartition ν)
      rw [YoungDiagram.card_ofPartition] at hrc
      exact ⟨⟨(Finset.mem_filter.mp hν).2, by omega⟩, YoungDiagram.card_ofPartition ν⟩
    · rw [Finset.mem_filter, mem_boundedYoungDiagrams] at hμ
      exact ⟨μ.toPartition hμ.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [YoungDiagram.ofPartition_toPartition hμ.2]; exact hμ.1.1⟩,
        YoungDiagram.ofPartition_toPartition hμ.2⟩
  · rfl

/-- **Cleared-denominator Cauchy determinant identity over any commutative ring `R`**:
`det [∏_{k ≠ j} (1 - u_i v_k)] = (∏_{i < j} (u_i - u_j)) * (∏_{i < j} (v_i - v_j))`,
proved via `Matrix.det_cauchySubMatrix` over `FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℤ)`. -/
theorem det_cauchyRecipCleared {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ ∏ k ∈ Finset.univ.erase j, (1 - u i * v k)).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j)) := by
  let P := MvPolynomial (Fin n ⊕ Fin n) ℤ; let K := FractionRing P
  let ι : P →+* K := algebraMap P K
  let X_u : Fin n → P := fun i ↦ MvPolynomial.X (Sum.inl i)
  let X_v : Fin n → P := fun j ↦ MvPolynomial.X (Sum.inr j)
  let U : Fin n → K := fun i ↦ ι (X_u i); let V : Fin n → K := fun j ↦ ι (X_v j)
  have hU : ∀ i, U i ≠ 0 := fun i h ↦ MvPolynomial.X_ne_zero (Sum.inl i)
    (IsFractionRing.injective P K (by rw [← map_zero ι] at h; exact h))
  have h1 : ∀ i j, 1 - U i * V j ≠ 0 := fun i j h ↦ by
    have hmap : ι (1 - X_u i * X_v j) = ι 0 := by
      rw [map_sub, map_one, map_mul, map_zero]; exact h
    have h0 := congrArg (MvPolynomial.eval fun _ : Fin n ⊕ Fin n ↦ (0 : ℤ))
      (IsFractionRing.injective P K hmap)
    simp only [X_u, X_v, map_sub, map_one, map_mul, MvPolynomial.eval_X, map_zero] at h0
    omega
  have hsub : ∀ i j, (U i)⁻¹ - V j ≠ 0 := fun i j h ↦ h1 i j <| by
    rw [show 1 - U i * V j = U i * ((U i)⁻¹ - V j) by rw [mul_sub, mul_inv_cancel₀ (hU i)], h,
      mul_zero]
  have hK : (Matrix.of fun i j : Fin n ↦ ∏ k ∈ Finset.univ.erase j, (1 - U i * V k)).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U i - U j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (V i - V j)) := by
    rw [show (Matrix.of fun i j : Fin n ↦ ∏ k ∈ Finset.univ.erase j, (1 - U i * V k)) =
        Matrix.of fun i j : Fin n ↦ ((∏ k, (1 - U i * V k)) * (U i)⁻¹) *
          Matrix.cauchySubMatrix (fun r ↦ (U r)⁻¹) V i j by
      ext i j; simp only [Matrix.of_apply, Matrix.cauchySubMatrix_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 - U i * V k) (Finset.mem_univ j)]
      calc ∏ k ∈ Finset.univ.erase j, (1 - U i * V k)
          = ((1 - U i * V j) * ∏ k ∈ Finset.univ.erase j, (1 - U i * V k)) * (1 - U i * V j)⁻¹ := by
            rw [mul_right_comm, mul_inv_cancel₀ (h1 i j), one_mul]
        _ = _ := by
            rw [← show (U i)⁻¹ * ((U i)⁻¹ - V j)⁻¹ = (1 - U i * V j)⁻¹ by
              rw [← mul_inv, mul_sub, mul_inv_cancel₀ (hU i)]]; ring,
      Matrix.det_mul_column, Matrix.det_cauchySubMatrix hsub]
    have hden : ∏ i : Fin n, ∏ j : Fin n, ((U i)⁻¹ - V j) =
        (∏ i : Fin n, (U i)⁻¹ ^ n) * ∏ i : Fin n, ∏ j : Fin n, (1 - U i * V j) := by
      simp_rw [show ∀ i j : Fin n, (U i)⁻¹ - V j = (U i)⁻¹ * (1 - U i * V j) from fun i j ↦ by
        rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ (hU i), one_mul],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnum_inv : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U i)⁻¹) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U j)⁻¹) = ∏ i : Fin n, (U i)⁻¹ ^ (n - 1) := by
      rw [show ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U j)⁻¹ =
          ∏ j : Fin n, ∏ i ∈ Finset.Iio j, (U j)⁻¹ by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simpa using hp)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1))
          (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_const, Finset.prod_const, ← pow_add]; congr 1
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_gt (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)),
        show Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i by
          ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
            Finset.mem_univ, and_true]
          exact ⟨fun h ↦ h.elim (·.ne') (·.ne), fun h ↦ (lt_or_gt_of_ne h).symm⟩,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp_rw [show ∀ i j : Fin n, ((U j)⁻¹ - (U i)⁻¹) * (V i - V j) =
        ((U i)⁻¹ * (U j)⁻¹) * ((U i - U j) * (V i - V j)) from fun i j ↦ by
      have := hU i; have := hU j; field_simp, Finset.prod_mul_distrib]
    rw [hnum_inv, hden,
      show ∀ a b c d : K, a * (b * c / d) = (a * b * c) / d from fun _ _ _ _ ↦ by ring,
      div_eq_iff (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (inv_ne_zero (hU i)))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ h1 i j))]
    calc _ = ((∏ i : Fin n, (U i)⁻¹) * (∏ i : Fin n, (U i)⁻¹ ^ (n - 1))) *
          (∏ i : Fin n, ∏ j : Fin n, (1 - U i * V j)) *
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (U i - U j)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (V i - V j))) := by ring
      _ = _ := by
          rw [show (∏ i : Fin n, (U i)⁻¹) * (∏ i : Fin n, (U i)⁻¹ ^ (n - 1)) =
              ∏ i : Fin n, (U i)⁻¹ ^ n by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← pow_succ', Nat.sub_add_cancel (by have := i.isLt; omega)]]; ring
  have hP : (Matrix.of fun i j : Fin n ↦ ∏ k ∈ Finset.univ.erase j, (1 - X_u i * X_v k)).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_u i - X_u j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_v i - X_v j)) := by
    apply IsFractionRing.injective P K; rw [RingHom.map_det, map_mul, map_prod, map_prod]
    convert hK using 2 <;> [ (ext i j; simp [ι, U, V]); simp [ι, U]; simp [ι, V] ]
  have hev := congrArg (MvPolynomial.aeval (Sum.elim u v)) hP
  rw [AlgHom.map_det, map_mul, map_prod, map_prod] at hev
  convert hev using 2 <;> [ (ext i j; simp [X_u, X_v]); simp [X_u]; simp [X_v] ]

/-- **Cauchy determinant formula for `(1 - u_i v_j)⁻¹` (Section 4, line 257)**:
over any field `K`, if `1 - u i * v j ≠ 0` for all `i, j`, then `det [(1 - u_i v_j)⁻¹]` equals
`(∏_{i < j} (u_i - u_j)) * (∏_{i < j} (v_i - v_j)) / ∏_{i, j} (1 - u_i v_j)`. -/
theorem det_cauchyRecipMatrix {K : Type*} [Field K] {n : ℕ} (u v : Fin n → K)
    (huv : ∀ i j, 1 - u i * v j ≠ 0) :
    (Matrix.of fun i j : Fin n ↦ (1 - u i * v j)⁻¹).det =
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j))) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - u i * v j)) := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ huv i j),
    mul_comm, ← det_cauchyRecipCleared u v, ← Matrix.det_mul_column]
  congr 1; ext i j; simp only [Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 - u i * v k) (Finset.mem_univ j),
    mul_right_comm, mul_inv_cancel₀ (huv i j), one_mul]

/-- **Cauchy determinant quotient form (Section 4, line 257)**: for injective `u, v : Fin n → K`
with `1 - u i * v j ≠ 0`, `det [(1 - u_i v_j)⁻¹]` divided by the product of Vandermondes equals
`∏_{i, j} (1 - u_i v_j)⁻¹`. -/
theorem det_cauchyRecipMatrix_div_vandermonde {K : Type*} [Field K] {n : ℕ} (u v : Fin n → K)
    (huv : ∀ i j, 1 - u i * v j ≠ 0) (hu : Function.Injective u) (hv : Function.Injective v) :
    (Matrix.of fun i j : Fin n ↦ (1 - u i * v j)⁻¹).det /
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j))) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - u i * v j)⁻¹ := by
  have hvu : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hu h)
  have hvv : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hv h)
  rw [det_cauchyRecipMatrix u v huv, div_div, mul_comm (∏ i, ∏ j, _), ← div_div,
    div_self (mul_ne_zero hvu hvv), one_div]; simp_rw [← Finset.prod_inv_distrib]

/-- **Cauchy identity in `PowerSeries R` (Theorem  + line 257)**, derived from
`det_cauchyPowerSeries_eq_vandermonde_mul_sum_schur` combined with `det_cauchyRecipCleared`,
matching `TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly`. -/
theorem cauchyIdentity_powerSeries {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) :
    PowerSeries.mk (fun d : ℕ ↦ ∑ μ : d.Partition,
        MvPolynomial.aeval u (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.aeval v (TauCeti.schurPoly (Fin n) R μ)) =
      ∏ i : Fin n, ∏ j : Fin n, PowerSeries.mk fun m : ℕ ↦ (u i * v j) ^ m := by
  let P := MvPolynomial (Fin n ⊕ Fin n) ℤ
  let X_u : Fin n → P := fun i ↦ MvPolynomial.X (Sum.inl i)
  let X_v : Fin n → P := fun j ↦ MvPolynomial.X (Sum.inr j)
  have huniv : PowerSeries.mk (fun d : ℕ ↦ ∑ μ : d.Partition,
        MvPolynomial.aeval X_u (TauCeti.schurPoly (Fin n) P μ) *
          MvPolynomial.aeval X_v (TauCeti.schurPoly (Fin n) P μ)) =
      ∏ i : Fin n, ∏ j : Fin n, PowerSeries.mk fun m : ℕ ↦ (X_u i * X_v j) ^ m := by
    let uT : Fin n → PowerSeries P := fun i ↦ PowerSeries.C (X_u i) * PowerSeries.X
    let vT : Fin n → PowerSeries P := fun j ↦ PowerSeries.C (X_v j)
    let M_mat := Matrix.of fun i j : Fin n ↦ PowerSeries.mk fun k : ℕ ↦ (X_u i * X_v j) ^ k
    have hmul_det :
        (∏ i : Fin n, ∏ j : Fin n, (1 - PowerSeries.C (X_u i * X_v j) * PowerSeries.X)) *
          M_mat.det =
        PowerSeries.C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_u i - X_u j)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_v i - X_v j))) * PowerSeries.X ^ n.choose 2 := by
      have hmat_eq : (Matrix.of fun i j : Fin n ↦
          (∏ k : Fin n, (1 - PowerSeries.C (X_u i * X_v k) * PowerSeries.X)) * M_mat i j) =
          Matrix.of fun i j : Fin n ↦ ∏ k ∈ Finset.univ.erase j, (1 - uT i * vT k) := by
        apply Matrix.ext; intro i j; simp only [Matrix.of_apply, M_mat, uT, vT]
        rw [← Finset.mul_prod_erase Finset.univ
            (fun k ↦ 1 - PowerSeries.C (X_u i * X_v k) * PowerSeries.X) (Finset.mem_univ j),
          mul_right_comm, mul_comm (1 - _), cauchyGeomSeries_mul_one_sub_eq_one, one_mul]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_mul]; ring
      rw [← Matrix.det_mul_column, hmat_eq, det_cauchyRecipCleared uT vT]
      have hvx : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (uT i - uT j)) =
          PowerSeries.C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_u i - X_u j)) *
            PowerSeries.X ^ n.choose 2 := by
        simp_rw [show ∀ i j : Fin n, uT i - uT j = PowerSeries.C (X_u i - X_u j) * PowerSeries.X
          from fun _ _ ↦ by simp only [uT, map_sub]; ring,
          Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
        rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
      have hvy : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (vT i - vT j)) =
          PowerSeries.C (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_v i - X_v j)) := by
        simp_rw [vT, ← map_sub, ← map_prod]
      rw [hvx, hvy, map_mul]; ring
    have hprod_inv :
        (∏ i : Fin n, ∏ j : Fin n, (1 - PowerSeries.C (X_u i * X_v j) * PowerSeries.X)) *
        (∏ i : Fin n, ∏ j : Fin n, PowerSeries.mk fun m : ℕ ↦ (X_u i * X_v j) ^ m) = 1 := by
      simp_rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ by
        rw [mul_comm, cauchyGeomSeries_mul_one_sub_eq_one]
    have hscaled : (PowerSeries.C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_u i - X_u j)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_v i - X_v j))) * PowerSeries.X ^ n.choose 2) *
          PowerSeries.mk (fun d : ℕ ↦ ∑ μ : d.Partition,
            MvPolynomial.aeval X_u (TauCeti.schurPoly (Fin n) P μ) *
              MvPolynomial.aeval X_v (TauCeti.schurPoly (Fin n) P μ)) =
        (PowerSeries.C ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_u i - X_u j)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_v i - X_v j))) * PowerSeries.X ^ n.choose 2) *
          (∏ i : Fin n, ∏ j : Fin n, PowerSeries.mk fun m : ℕ ↦ (X_u i * X_v j) ^ m) := by
      rw [← det_cauchyPowerSeries_eq_vandermonde_mul_sum_schur X_u X_v]
      calc M_mat.det = 1 * M_mat.det := (one_mul _).symm
        _ = ((∏ i, ∏ j, PowerSeries.mk fun m ↦ (X_u i * X_v j) ^ m) *
              (∏ i, ∏ j, (1 - PowerSeries.C (X_u i * X_v j) * PowerSeries.X))) * M_mat.det := by
            rw [mul_comm (∏ i, ∏ j, PowerSeries.mk _), hprod_inv]
        _ = _ := by rw [mul_assoc, hmul_det, mul_comm]
    have hvu_ne : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_u i - X_u j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj h ↦ by
        have hev := congrArg (MvPolynomial.eval
          (Sum.elim (fun k : Fin n ↦ (k : ℤ)) (fun _ : Fin n ↦ (0 : ℤ)))) h
        simp only [X_u, map_sub, MvPolynomial.eval_X, Sum.elim_inl, map_zero, sub_eq_zero] at hev
        exact (Finset.mem_Ioi.mp hj).ne (Fin.ext (Int.ofNat.inj hev))
    have hvv_ne : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X_v i - X_v j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj h ↦ by
        have hev := congrArg (MvPolynomial.eval
          (Sum.elim (fun _ : Fin n ↦ (0 : ℤ)) (fun k : Fin n ↦ (k : ℤ)))) h
        simp only [X_v, map_sub, MvPolynomial.eval_X, Sum.elim_inr, map_zero, sub_eq_zero] at hev
        exact (Finset.mem_Ioi.mp hj).ne (Fin.ext (Int.ofNat.inj hev))
    apply PowerSeries.ext; intro d
    have hcoeff := congrArg (PowerSeries.coeff (d + n.choose 2)) hscaled
    simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hcoeff
    exact mul_left_cancel₀ hvv_ne (mul_left_cancel₀ hvu_ne hcoeff)
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim u v)
  have hφ_u : ∀ i : Fin n, φ (X_u i) = u i := fun i ↦ by
    dsimp [φ, X_u]; rw [MvPolynomial.eval₂Hom_X', Sum.elim_inl]
  have hφ_v : ∀ j : Fin n, φ (X_v j) = v j := fun j ↦ by
    dsimp [φ, X_v]; rw [MvPolynomial.eval₂Hom_X', Sum.elim_inr]
  have hmap_schur : ∀ {d : ℕ} (w : Fin n → P) (μ : d.Partition),
      φ (MvPolynomial.aeval w (TauCeti.schurPoly (Fin n) P μ)) =
        MvPolynomial.aeval (fun i ↦ φ (w i)) (TauCeti.schurPoly (Fin n) R μ) := fun w μ ↦ by
    rw [← TauCeti.map_schurPoly μ (Int.castRingHom P),
      ← TauCeti.map_schurPoly μ (Int.castRingHom R)]
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp, MvPolynomial.hom_eval₂,
      Subsingleton.elim (φ.comp (Int.castRingHom P)) (Int.castRingHom R)]
  apply PowerSeries.ext; intro d
  have hd := congrArg (PowerSeries.coeff d) (congrArg (PowerSeries.map φ) huniv)
  rw [show PowerSeries.map φ
        (∏ i : Fin n, ∏ j : Fin n, PowerSeries.mk fun m : ℕ ↦ (X_u i * X_v j) ^ m) =
      ∏ i : Fin n, ∏ j : Fin n, PowerSeries.mk fun m : ℕ ↦ (u i * v j) ^ m by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    ext m; simp [PowerSeries.coeff_map, PowerSeries.coeff_mk, hφ_u, hφ_v],
    PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum] at hd
  rw [PowerSeries.coeff_mk, ← hd]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, hmap_schur X_u μ, hmap_schur X_v μ]; simp only [hφ_u, hφ_v]

/-- **Degree-`d` Cauchy identity**: extracting coefficient `d` from `cauchyIdentity_powerSeries`
recovers `TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly`. -/
theorem cauchyIdentity_degree {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) (d : ℕ) :
    ∑ μ : d.Partition,
        MvPolynomial.aeval u (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.aeval v (TauCeti.schurPoly (Fin n) R μ) =
      MvPolynomial.aeval (fun p : Fin n × Fin n ↦ u p.1 * v p.2)
        (MvPolynomial.hsymm (Fin n × Fin n) R d) := by
  have h1 := congrArg (PowerSeries.coeff d) (cauchyIdentity_powerSeries u v)
  have h2 := congrArg (PowerSeries.coeff d)
    (TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly (R := R) u v)
  rw [PowerSeries.coeff_mk] at h1 h2; rw [h1, ← h2, TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly]

/-- **Analytic cutoff limit of Theorem  over a normed field `K`**:
when `‖u i * v j‖ < 1` for all `i, j` and `u, v` are injective, the finite Young-diagram sum
`∑_{μ ⊆ n × (M + 1 - n)} s_μ(u) s_μ(v)` converges as `M → ∞` to `∏_{i, j} (1 - u_i v_j)⁻¹`. -/
theorem cauchyIdentity_cutoff_tendsto {K : Type*} [NormedField K] {n : ℕ}
    (u v : Fin n → K) (hnorm : ∀ i j, ‖u i * v j‖ < 1)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ μ ∈ boundedYoungDiagrams n (M + 1 - n),
        MvPolynomial.aeval u (TauCeti.diagramSchurPoly n K μ) *
          MvPolynomial.aeval v (TauCeti.diagramSchurPoly n K μ))
      Filter.atTop (nhds (∏ i : Fin n, ∏ j : Fin n, (1 - u i * v j)⁻¹)) := by
  have huv : ∀ i j, 1 - u i * v j ≠ 0 := fun i j h ↦ by
    have hlt := hnorm i j; rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  let x : ℤ → K := fun k ↦ if h : 1 ≤ k ∧ k ≤ (n : ℤ) then u ⟨(k - 1).toNat, by omega⟩ else 0
  let y : ℤ → K := fun k ↦ if h : 1 ≤ k ∧ k ≤ (n : ℤ) then v ⟨(k - 1).toNat, by omega⟩ else 0
  have hx0 : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0 := fun _ _ ↦ dite_eq_right_iff.mpr fun _ ↦ by omega
  have hy0 : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → y k = 0 := fun _ _ ↦ dite_eq_right_iff.mpr fun _ ↦ by omega
  have hxv : ∀ i : Fin n, x ((i : ℤ) + 1) = u i := fun i ↦ by
    have h1 : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (n : ℤ) := by omega
    simp only [x, h1, and_self, ↓reduceDIte]; exact congrArg u (Fin.ext (by simp))
  have hyv : ∀ j : Fin n, y ((j : ℤ) + 1) = v j := fun j ↦ by
    have h1 : 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (n : ℤ) := by omega
    simp only [y, h1, and_self, ↓reduceDIte]; exact congrArg v (Fin.ext (by simp))
  have hmat_lim : Filter.Tendsto
      (fun M : ℕ ↦ Matrix.of fun i j : Fin n ↦
        cauchyCutoffPathWeightSum n M x y (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j))
      Filter.atTop (nhds (Matrix.of fun i j : Fin n ↦ (1 - u i * v j)⁻¹)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa [hxv i, hyv j] using cauchyCutoffPathWeightSum_tendsto_inv n x y hx0 hy0 i j
        (by rw [hxv i, hyv j]; exact hnorm i j)
  let Vprod : K := (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j))
  have hVne : Vprod ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hu h))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hv h))
  have hdiv_lim := ((Continuous.tendsto (continuous_id.matrix_det) _).comp hmat_lim).div_const Vprod
  dsimp only [id_eq, Function.comp_def] at hdiv_lim
  rw [show (Matrix.of fun i j : Fin n ↦ (1 - u i * v j)⁻¹).det / Vprod =
      ∏ i : Fin n, ∏ j : Fin n, (1 - u i * v j)⁻¹ from
    det_cauchyRecipMatrix_div_vandermonde u v huv hu hv] at hdiv_lim
  refine hdiv_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n] with M hM
  rw [det_cauchyCutoffPathWeightSum_eq_sum_youngDiagram n M x y hx0 hy0,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n ≤ M + 1) h]
  simp_rw [hxv, hyv]; exact mul_div_cancel_left₀ _ hVne

/-- Concrete non-vacuity witness on `Fin 2` over `ℚ` at `u = (1/2, 1/3)`, `v = (1/2, 1/5)`:
verifies the Cauchy determinant Vandermonde quotient `∏_{i, j} (1 - u_i v_j)⁻¹ = 40 / 21 ≠ 0`
and the degree-2 Cauchy identity `∑_{μ ⊢ 2} s_μ(u) s_μ(v) = h_2(u_i v_j)`. -/
theorem cauchyIdentity_witness_fin_two :
    let u : Fin 2 → ℚ := ![1 / 2, 1 / 3]
    let v : Fin 2 → ℚ := ![1 / 2, 1 / 5]
    (Matrix.of fun i j : Fin 2 ↦ (1 - u i * v j)⁻¹).det /
        ((∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (u i - u j)) *
          (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (v i - v j))) =
      ∏ i : Fin 2, ∏ j : Fin 2, (1 - u i * v j)⁻¹ ∧
      (∏ i : Fin 2, ∏ j : Fin 2, (1 - u i * v j)⁻¹) = 40 / 21 ∧
      (∏ i : Fin 2, ∏ j : Fin 2, (1 - u i * v j)⁻¹) ≠ 0 ∧
      (∑ μ : Nat.Partition 2,
        MvPolynomial.aeval u (TauCeti.schurPoly (Fin 2) ℚ μ) *
          MvPolynomial.aeval v (TauCeti.schurPoly (Fin 2) ℚ μ)) =
      MvPolynomial.aeval (fun p : Fin 2 × Fin 2 ↦ u p.1 * v p.2)
        (MvPolynomial.hsymm (Fin 2 × Fin 2) ℚ 2) := by
  intro u v
  have huv : ∀ i j : Fin 2, 1 - u i * v j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> [change 1 - (1 / 2 : ℚ) * (1 / 2) ≠ 0;
      change 1 - (1 / 2 : ℚ) * (1 / 5) ≠ 0; change 1 - (1 / 3 : ℚ) * (1 / 2) ≠ 0;
      change 1 - (1 / 3 : ℚ) * (1 / 5) ≠ 0] <;> norm_num
  have hu : Function.Injective u := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> [rfl; (change (1 / 2 : ℚ) = 1 / 3 at h; norm_num at h);
      (change (1 / 3 : ℚ) = 1 / 2 at h; norm_num at h); rfl]
  have hv : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> [rfl; (change (1 / 2 : ℚ) = 1 / 5 at h; norm_num at h);
      (change (1 / 5 : ℚ) = 1 / 2 at h; norm_num at h); rfl]
  have hval : (∏ i : Fin 2, ∏ j : Fin 2, (1 - u i * v j)⁻¹) = 40 / 21 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    change ((1 - (1 / 2 : ℚ) * (1 / 2))⁻¹ * (1 - (1 / 2 : ℚ) * (1 / 5))⁻¹) *
      ((1 - (1 / 3 : ℚ) * (1 / 2))⁻¹ * (1 - (1 / 3 : ℚ) * (1 / 5))⁻¹) = 40 / 21; norm_num
  exact ⟨det_cauchyRecipMatrix_div_vandermonde u v huv hu hv, hval,
    by rw [hval]; norm_num, cauchyIdentity_degree u v 2⟩

end CauchyIdentity

end Papers.arxiv_2003_09215
