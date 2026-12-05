module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14861.NewFamily
public import Papers.arxiv_2012_14861.DegreeThreeFour
public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Rank-Metric Codes from $\sigma$-Linearized Trinomials

This module formalizes Section 7.1 of Santonastaso and Zullo (*Linearized trinomials with maximum
kernel*, `arXiv:2012.14861`), all under standard Lean axioms:

* `trinomialCodeMap`, `trinomialLinearCode`, `trinomialMatrixCode`: canonical representation of the
  trinomial rank-metric code $\mathcal{C}_{d, n, \sigma} = \langle x, x^\sigma, x^{\sigma^d}
  \rangle_{\mathbb{F}_{q^n}}$ both as an $F$-subspace of $E \to_F E$ and as a matrix rank-metric
  code in $M_n(F)$ via an $F$-basis $\gamma$ of $E$.
* Structural bridge lemmas (`trinomialCodeMap_injective`, `finrank_trinomialLinearCode`,
  `finrank_trinomialMatrixCode`, `rank_toMatrix_eq_sub_finrank_ker`,
  `sub_le_minRankDist_trinomialMatrixCode`, `card_weight_sub_eq_mul_card_maxKer`,
  `isMRD_trinomialMatrixCode_three_iff`): dimension $3n$, minimum distance at least $n - d$,
  counting bijection between weight-$(n - d)$ codewords and maximum-kernel trinomials, and the
  MRD characterization for $d = 3$.
* **Corollary 7.1** (`cor_C3n_four_five`, `cor_C3n_six`, `cor_C3n_seven`, `cor_C3n_eight`):
  exact counts of weight-$(n - 3)$ codewords in $\mathcal{C}_{3, n, \sigma}$ for $n \in
  \{4, 5, 6, 7, 8\}$ and MRD characterizations for $n = 7$ and $n = 8$.
* **Corollary 7.2** (`cor_C4n_five_to_eleven`, `cor_C4n_eight_twelve`, `cor_C4n_thirteen`,
  `cor_C4n_fifteen`): exact counts of weight-$(n - 4)$ codewords in $\mathcal{C}_{4, n, \sigma}$
  for $5 \le n \le 13$ and $n = 15$.
* **Corollary 7.3** (`cor_Cdn_not_dvd`, `cor_Cdn_dvd`, `cor_Cdn_plus_one`, `cor_Cdn_sq_sub_one`)
  and `cor_Cdn_dvd_eq_counterexample`: general weight-$(n - d)$ codeword counts for
  $\mathcal{C}_{d, n, \sigma}$ when $d < n$, together with the boundary counterexample at $n = d$.
-/

public section

namespace Papers.arxiv_2012_14861

section TrinomialCodes

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The $F$-linear map sending $(c_0, c_1, c_2) \in E^3$ to the $\sigma$-linearized trinomial
endomorphism $x \mapsto c_0 x + c_1 \sigma(x) + c_2 \sigma^d(x)$ of $E$. -/
def trinomialCodeMap (σ : E ≃ₐ[F] E) (d : ℕ) : (E × E × E) →ₗ[F] (E →ₗ[F] E) where
  toFun c :=
    LinearMap.mulLeft F c.1 + (LinearMap.mulLeft F c.2.1).comp σ.toLinearMap +
      (LinearMap.mulLeft F c.2.2).comp (σ ^ d).toLinearMap
  map_add' c₁ c₂ := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, AlgEquiv.toLinearMap_apply]
    ring
  map_smul' r c := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, AlgEquiv.toLinearMap_apply, LinearMap.smul_apply,
      RingHom.id_apply]
    simp only [Algebra.smul_def]
    ring

lemma trinomialCodeMap_def (σ : E ≃ₐ[F] E) (d : ℕ) (c : E × E × E) :
    trinomialCodeMap σ d c =
      LinearMap.mulLeft F c.1 + (LinearMap.mulLeft F c.2.1).comp σ.toLinearMap +
        (LinearMap.mulLeft F c.2.2).comp (σ ^ d).toLinearMap := by
  rfl

@[simp]
lemma trinomialCodeMap_apply (σ : E ≃ₐ[F] E) (d : ℕ) (c : E × E × E) (x : E) :
    trinomialCodeMap σ d c x = c.1 * x + c.2.1 * σ x + c.2.2 * (σ ^ d) x := by
  simp [trinomialCodeMap]

/-- The $\sigma$-linearized trinomial code $\mathcal{C}_{d, n, \sigma} = \langle x, x^\sigma,
x^{\sigma^d} \rangle_E$ as an $F$-subspace of $E \to_F E$. -/
def trinomialLinearCode (σ : E ≃ₐ[F] E) (d : ℕ) : Submodule F (E →ₗ[F] E) :=
  LinearMap.range (trinomialCodeMap σ d)

lemma trinomialLinearCode_def (σ : E ≃ₐ[F] E) (d : ℕ) :
    trinomialLinearCode σ d = LinearMap.range (trinomialCodeMap σ d) := by rfl

lemma mem_trinomialLinearCode_iff (σ : E ≃ₐ[F] E) (d : ℕ) (f : E →ₗ[F] E) :
    f ∈ trinomialLinearCode σ d ↔ ∃ c : E × E × E, trinomialCodeMap σ d c = f :=
  Iff.rfl

/-- The matrix rank-metric code representing $\mathcal{C}_{d, n, \sigma}$ in $M_n(F)$ with respect
to an $F$-basis $\gamma$ of $E$. -/
noncomputable def trinomialMatrixCode {n : ℕ} (γ : Module.Basis (Fin n) F E)
    (σ : E ≃ₐ[F] E) (d : ℕ) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  (trinomialLinearCode σ d).map (LinearMap.toMatrix γ γ).toLinearMap

lemma trinomialMatrixCode_def {n : ℕ} (γ : Module.Basis (Fin n) F E) (σ : E ≃ₐ[F] E) (d : ℕ) :
    trinomialMatrixCode γ σ d =
      (trinomialLinearCode σ d).map (LinearMap.toMatrix γ γ).toLinearMap := by rfl

lemma mem_trinomialMatrixCode_iff {n : ℕ} (γ : Module.Basis (Fin n) F E)
    (σ : E ≃ₐ[F] E) (d : ℕ) (M : Matrix (Fin n) (Fin n) F) :
    M ∈ trinomialMatrixCode γ σ d ↔
      ∃ f ∈ trinomialLinearCode σ d, LinearMap.toMatrix γ γ f = M :=
  Submodule.mem_map

private lemma trinomialCodeMap_eq_sigmaPolyEval (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 2 ≤ d)
    (c : E × E × E) :
    trinomialCodeMap σ d c =
      sigmaPolyEval σ d
        (fun i : Fin (d + 1) =>
          if i.1 = 0 then c.1 else if i.1 = 1 then c.2.1 else if i.1 = d then c.2.2 else 0) := by
  ext x
  rw [trinomialCodeMap_apply, sigmaPolyEval_apply]
  have hterm :
      (∑ i : Fin (d + 1),
        (if i.1 = 0 then c.1 else if i.1 = 1 then c.2.1 else if i.1 = d then c.2.2 else 0) *
          (σ ^ (i : ℕ)) x) =
      (∑ i : Fin (d + 1), if i = 0 then c.1 * x else 0) +
      (∑ i : Fin (d + 1), if i = ⟨1, by omega⟩ then c.2.1 * σ x else 0) +
      (∑ i : Fin (d + 1), if i = Fin.last d then c.2.2 * (σ ^ d) x else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : i = 0
    · subst h0
      have h01 : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h0d : (0 : Fin (d + 1)) ≠ Fin.last d := by simp [Fin.ext_iff]; omega
      simp only [Fin.val_zero, ↓reduceIte, pow_zero, AlgEquiv.one_apply, h01, h0d, add_zero]
    · by_cases h1 : i = ⟨1, by omega⟩
      · subst h1
        have h1d : (⟨1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := by simp [Fin.ext_iff]; omega
        simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte, pow_one, h0, h1d, zero_add, add_zero]
      · by_cases hd' : i = Fin.last d
        · subst hd'
          simp only [Fin.val_last, show d ≠ 0 by omega, show d ≠ 1 by omega, ↓reduceIte, h0, h1,
            zero_add]
        · have hv0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hv1 : i.1 ≠ 1 := fun h => h1 (Fin.ext h)
          have hvd : i.1 ≠ d := fun h => hd' (Fin.ext h)
          simp only [hv0, hv1, hvd, ↓reduceIte, zero_mul, h0, h1, hd', add_zero]
  rw [hterm, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma trinomialCodeMap_eq_sigmaPolyEval_one (σ : E ≃ₐ[F] E) (d : ℕ) (c₀ c₁ : E) :
    trinomialCodeMap σ d (c₀, c₁, 0) =
      sigmaPolyEval σ 1 (fun i : Fin 2 => if i.1 = 0 then c₀ else c₁) := by
  ext x
  rw [trinomialCodeMap_apply, sigmaPolyEval_apply, Fin.sum_univ_two]
  simp

/-- For $2 \le d < [E : F]$ and a generator $\sigma$ of $\mathrm{Gal}(E / F)$, the map
$(c_0, c_1, c_2) \mapsto c_0 x + c_1 \sigma(x) + c_2 \sigma^d(x)$ is injective. -/
theorem trinomialCodeMap_injective [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hdn : d < Module.finrank F E) :
    Function.Injective (trinomialCodeMap σ d) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hc_ne
  let coeffs : Fin (d + 1) → E :=
    fun i => if i.1 = 0 then c.1 else if i.1 = 1 then c.2.1 else if i.1 = d then c.2.2 else 0
  have hcoeffs_ne : coeffs ≠ 0 := by
    intro h0
    apply hc_ne
    have h1 : c.1 = 0 := by
      have := congrFun h0 ⟨0, by omega⟩
      simpa [coeffs] using this
    have h2 : c.2.1 = 0 := by
      have := congrFun h0 ⟨1, by omega⟩
      simpa [coeffs] using this
    have h3 : c.2.2 = 0 := by
      have := congrFun h0 ⟨d, by omega⟩
      simpa [coeffs, show d ≠ 0 by omega, show d ≠ 1 by omega] using this
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hle : Module.finrank F (LinearMap.ker (sigmaPolyEval σ d coeffs)) ≤ d :=
    finrank_ker_sigmaPolyEval_le hσ hcoeffs_ne
  have hzero : sigmaPolyEval σ d coeffs = 0 := by
    rw [← trinomialCodeMap_eq_sigmaPolyEval σ hd c, hc]
  rw [hzero, LinearMap.ker_zero, finrank_top] at hle
  omega

/-- Every nonzero codeword in $\mathcal{C}_{d, n, \sigma}$ ($2 \le d < [E : F]$) has $F$-kernel
dimension at most $d$. -/
theorem finrank_ker_le_of_mem_trinomialLinearCode [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 2 ≤ d) {f : E →ₗ[F] E}
    (hf : f ∈ trinomialLinearCode σ d) (hf_ne : f ≠ 0) :
    Module.finrank F (LinearMap.ker f) ≤ d := by
  obtain ⟨c, rfl⟩ := (mem_trinomialLinearCode_iff σ d f).mp hf
  let coeffs : Fin (d + 1) → E :=
    fun i => if i.1 = 0 then c.1 else if i.1 = 1 then c.2.1 else if i.1 = d then c.2.2 else 0
  have hcoeffs_ne : coeffs ≠ 0 := by
    intro h0
    apply hf_ne
    rw [trinomialCodeMap_eq_sigmaPolyEval σ hd c]
    change sigmaPolyEval σ d coeffs = 0
    rw [h0]
    ext x
    simp
  rw [trinomialCodeMap_eq_sigmaPolyEval σ hd c]
  exact finrank_ker_sigmaPolyEval_le hσ hcoeffs_ne

/-- For $2 \le d < [E : F]$, the linearized trinomial code $\mathcal{C}_{d, n, \sigma}$ has
$F$-dimension $3 [E : F]$. -/
theorem finrank_trinomialLinearCode [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hdn : d < Module.finrank F E) :
    Module.finrank F (trinomialLinearCode σ d) = 3 * Module.finrank F E := by
  rw [trinomialLinearCode_def,
    LinearMap.finrank_range_of_inj (trinomialCodeMap_injective hσ hd hdn),
    Module.finrank_prod, Module.finrank_prod]
  ring

/-- The matrix rank of the basis matrix of an $F$-linear endomorphism $f : E \to_F E$ equals
$n - \dim_F(\ker f)$. -/
theorem rank_toMatrix_eq_sub_finrank_ker {n : ℕ} (γ : Module.Basis (Fin n) F E)
    (f : E →ₗ[F] E) :
    (LinearMap.toMatrix γ γ f).rank = n - Module.finrank F (LinearMap.ker f) := by
  have : Module.Finite F E := Module.Finite.of_basis γ
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have hmul : (LinearMap.toMatrix γ γ f).mulVecLin =
      γ.equivFun.toLinearMap.comp (f.comp γ.equivFun.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    funext i
    have h := congrFun (LinearMap.toMatrix_mulVec_repr γ γ f (γ.equivFun.symm v)) i
    have hrepr : ⇑(γ.repr (γ.equivFun.symm v)) = v := γ.equivFun.apply_symm_apply v
    rw [hrepr] at h
    exact h
  have hrange : LinearMap.range (LinearMap.toMatrix γ γ f).mulVecLin =
      (LinearMap.range f).map γ.equivFun.toLinearMap := by
    rw [hmul, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hrank : (LinearMap.toMatrix γ γ f).rank = Module.finrank F (LinearMap.range f) := by
    rw [Matrix.rank, hrange, LinearEquiv.finrank_map_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hfin] at hrn
  omega

/-- For $2 \le d < n$, the matrix trinomial code $\mathcal{C}_{d, n, \sigma}$ has $F$-dimension
$3n$. -/
theorem finrank_trinomialMatrixCode {n : ℕ} (γ : Module.Basis (Fin n) F E) [Finite E]
    {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 2 ≤ d) (hdn : d < n) :
    Module.finrank F (trinomialMatrixCode γ σ d) = 3 * n := by
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [trinomialMatrixCode_def, LinearEquiv.finrank_map_eq,
    finrank_trinomialLinearCode hσ hd (hfin.symm ▸ hdn), hfin]

/-- Every nonzero matrix in `trinomialMatrixCode γ σ d` ($2 \le d < n$) has rank at least
$n - d$. -/
theorem sub_le_rank_of_mem_trinomialMatrixCode {n : ℕ} (γ : Module.Basis (Fin n) F E) [Finite E]
    {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) F} (hM : M ∈ trinomialMatrixCode γ σ d) (hM_ne : M ≠ 0) :
    n - d ≤ M.rank := by
  obtain ⟨f, hf, rfl⟩ := (mem_trinomialMatrixCode_iff γ σ d M).mp hM
  have hf_ne : f ≠ 0 := fun h0 => hM_ne (by simp [h0])
  rw [rank_toMatrix_eq_sub_finrank_ker γ f]
  have hker := finrank_ker_le_of_mem_trinomialLinearCode hσ hd hf hf_ne
  omega

/-- For $2 \le d < n$, the minimum rank distance of `trinomialMatrixCode γ σ d` is at least
$n - d$. -/
theorem sub_le_minRankDist_trinomialMatrixCode {n : ℕ} (γ : Module.Basis (Fin n) F E) [Finite E]
    {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 2 ≤ d) (hdn : d < n) :
    n - d ≤
      RankMetric.minRankDist (trinomialMatrixCode γ σ d : Set (Matrix (Fin n) (Fin n) F)) := by
  have hne : trinomialMatrixCode γ σ d ≠ ⊥ := by
    intro hbot
    have hdim := finrank_trinomialMatrixCode γ hσ hd hdn
    rw [hbot, finrank_bot] at hdim
    omega
  rw [RankMetric.le_minRankDist_iff_forall_ne_zero hne]
  intro M hM hM_ne
  exact sub_le_rank_of_mem_trinomialMatrixCode γ hσ hd hM hM_ne

/-- For $d < n$, codewords of matrix rank $n - d$ in `trinomialMatrixCode γ σ d` correspond
bijectively to codewords of $F$-kernel dimension $d$ in `trinomialLinearCode σ d`. -/
theorem card_weight_sub_eq_card_ker_eq {n : ℕ} (γ : Module.Basis (Fin n) F E)
    (σ : E ≃ₐ[F] E) {d : ℕ} (hdn : d < n) :
    Nat.card {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} =
      Nat.card {f : trinomialLinearCode σ d // Module.finrank F (LinearMap.ker f.1) = d} := by
  have : Module.Finite F E := Module.Finite.of_basis γ
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  let e : {f : trinomialLinearCode σ d // Module.finrank F (LinearMap.ker f.1) = d} ≃
      {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} :=
    { toFun := fun f =>
        ⟨⟨LinearMap.toMatrix γ γ f.1.1,
            (mem_trinomialMatrixCode_iff γ σ d _).mpr ⟨f.1.1, f.1.2, rfl⟩⟩,
          by rw [rank_toMatrix_eq_sub_finrank_ker γ f.1.1, f.2]⟩
      invFun := fun M =>
        ⟨⟨(LinearMap.toMatrix γ γ).symm M.1.1, by
            obtain ⟨f, hf, hMf⟩ := (mem_trinomialMatrixCode_iff γ σ d M.1.1).mp M.1.2
            simpa [← hMf] using hf⟩,
          by
            have hle :
                Module.finrank F (LinearMap.ker ((LinearMap.toMatrix γ γ).symm M.1.1)) ≤ n :=
              (Submodule.finrank_le _).trans_eq hfin
            have hrank := rank_toMatrix_eq_sub_finrank_ker γ ((LinearMap.toMatrix γ γ).symm M.1.1)
            simp only [LinearEquiv.apply_symm_apply, M.2] at hrank
            dsimp only
            omega⟩
      left_inv := fun f => by ext; simp
      right_inv := fun M => by ext; simp }
  exact (Nat.card_congr e).symm

/-- Master counting formula: for $2 \le d < n$, the number of weight-$(n - d)$ codewords in
`trinomialMatrixCode γ σ d` equals $(q^n - 1)$ times the number of pairs $(a, b) \in E^2$ whose
$\sigma$-linearized trinomial $ax + bx^\sigma - x^{\sigma^d}$ has $F$-kernel dimension $d$. -/
theorem card_weight_sub_eq_mul_card_maxKer [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E)
    {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 2 ≤ d) (hdn : d < n) :
    Nat.card {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} =
      (Fintype.card F ^ n - 1) *
        Nat.card
          {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ d p.1 p.2)) = d} := by
  classical
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_card_ker_eq γ σ hdn]
  let Φ : Eˣ × {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ d p.1 p.2)) = d} →
      {f : trinomialLinearCode σ d // Module.finrank F (LinearMap.ker f.1) = d} :=
    fun ⟨η, ⟨p, hp⟩⟩ =>
      ⟨⟨trinomialCodeMap σ d ((η : E) * p.1, (η : E) * p.2, -(η : E)),
          (mem_trinomialLinearCode_iff σ d _).mpr ⟨_, rfl⟩⟩, by
        have hker :
            LinearMap.ker (trinomialCodeMap σ d ((η : E) * p.1, (η : E) * p.2, -(η : E))) =
              LinearMap.ker (sigmaTrinomial σ d p.1 p.2) := by
          ext x
          simp only [LinearMap.mem_ker, trinomialCodeMap_apply, sigmaTrinomial_apply]
          have hfac :
              (η : E) * p.1 * x + (η : E) * p.2 * σ x + -(η : E) * (σ ^ d) x =
                (η : E) * (p.1 * x + p.2 * σ x - (σ ^ d) x) := by ring
          rw [hfac, mul_eq_zero, or_iff_right η.ne_zero]
        rw [hker, hp]⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨η₁, ⟨⟨a₁, b₁⟩, h₁⟩⟩ ⟨η₂, ⟨⟨a₂, b₂⟩, h₂⟩⟩ heq
    have hmap :
        trinomialCodeMap σ d ((η₁ : E) * a₁, (η₁ : E) * b₁, -(η₁ : E)) =
          trinomialCodeMap σ d ((η₂ : E) * a₂, (η₂ : E) * b₂, -(η₂ : E)) :=
      congrArg (fun z => z.1.1) heq
    have hc := trinomialCodeMap_injective hσ hd (hfin.symm ▸ hdn) hmap
    have h3 : -(η₁ : E) = -(η₂ : E) := congrArg (fun t => t.2.2) hc
    have hη : η₁ = η₂ := Units.ext (neg_injective h3)
    subst hη
    have h1' : (η₁ : E) * a₁ = (η₁ : E) * a₂ := congrArg Prod.fst hc
    have h2' : (η₁ : E) * b₁ = (η₁ : E) * b₂ := congrArg (fun t => t.2.1) hc
    have ha : a₁ = a₂ := mul_left_cancel₀ η₁.ne_zero h1'
    have hb : b₁ = b₂ := mul_left_cancel₀ η₁.ne_zero h2'
    subst ha; subst hb; rfl
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨⟨f, hf⟩, hker⟩
    obtain ⟨⟨c₀, c₁, c₂⟩, rfl⟩ := (mem_trinomialLinearCode_iff σ d f).mp hf
    have hc₂ : c₂ ≠ 0 := by
      intro h0
      subst h0
      by_cases hc01 : c₀ = 0 ∧ c₁ = 0
      · rcases hc01 with ⟨rfl, rfl⟩
        have hz : trinomialCodeMap σ d (0, 0, 0) = 0 := by ext x; simp
        have hker' : Module.finrank F (LinearMap.ker (trinomialCodeMap σ d (0, 0, 0))) = d := hker
        rw [hz, LinearMap.ker_zero, finrank_top, hfin] at hker'
        omega
      · let c' : Fin 2 → E := fun i => if i.1 = 0 then c₀ else c₁
        have hc'_ne : c' ≠ 0 := by
          intro hzero
          apply hc01
          exact ⟨by simpa [c'] using congrFun hzero 0, by simpa [c'] using congrFun hzero 1⟩
        have hle := finrank_ker_sigmaPolyEval_le hσ hc'_ne
        have hker' : Module.finrank F (LinearMap.ker (trinomialCodeMap σ d (c₀, c₁, 0))) = d := hker
        rw [← trinomialCodeMap_eq_sigmaPolyEval_one σ d c₀ c₁, hker'] at hle
        omega
    let η : Eˣ := Units.mk0 (-c₂) (neg_ne_zero.mpr hc₂)
    let a : E := (η⁻¹ : Eˣ) * c₀
    let b : E := (η⁻¹ : Eˣ) * c₁
    have hηa : (η : E) * a = c₀ := by
      dsimp only [a]
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have hηb : (η : E) * b = c₁ := by
      dsimp only [b]
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have hηc : -(η : E) = c₂ := by
      change -(-c₂) = c₂
      exact neg_neg c₂
    have hker_ab : Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d := by
      have hkeq : LinearMap.ker (sigmaTrinomial σ d a b) =
          LinearMap.ker (trinomialCodeMap σ d (c₀, c₁, c₂)) := by
        ext x
        simp only [LinearMap.mem_ker, sigmaTrinomial_apply, trinomialCodeMap_apply]
        have hfac :
            c₀ * x + c₁ * σ x + c₂ * (σ ^ d) x =
              (η : E) * (a * x + b * σ x - (σ ^ d) x) := by
          rw [← hηa, ← hηb, ← hηc]
          ring
        rw [hfac, mul_eq_zero, or_iff_right η.ne_zero]
      rw [hkeq, hker]
    refine ⟨⟨η, ⟨(a, b), hker_ab⟩⟩, ?_⟩
    ext1; ext1
    simp only [Φ, hηa, hηb, hηc]
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩), Nat.card_prod]
  congr 1
  have hcardE : Fintype.card E = Fintype.card F ^ n := by
    simpa [hfin] using Module.card_eq_pow_finrank (K := F) (V := E)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardE]

/-- For $d = 3 < n$, the trinomial matrix code `trinomialMatrixCode γ σ 3` is MRD if and only if
it contains no codewords of rank $n - 3$. -/
theorem isMRD_trinomialMatrixCode_three_iff [Finite F] {n : ℕ} (γ : Module.Basis (Fin n) F E)
    {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ) (hn : 3 < n) :
    RankMetric.IsMRD (trinomialMatrixCode γ σ 3) ↔
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  set C := trinomialMatrixCode γ σ 3
  set dmin := RankMetric.minRankDist (C : Set (Matrix (Fin n) (Fin n) F))
  have hdim : Module.finrank F C = 3 * n :=
    finrank_trinomialMatrixCode γ hσ (by decide) hn
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hd_lo : n - 3 ≤ dmin :=
    sub_le_minRankDist_trinomialMatrixCode γ hσ (by decide) hn
  have hsing := RankMetric.finrank_le_singleton_bound hne
  simp only [Fintype.card_fin, max_self, min_self, hdim] at hsing
  have hd_hi : dmin ≤ n - 2 := by
    have h3 : 3 ≤ n - dmin + 1 := Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hsing)
      (by omega)
    omega
  rw [RankMetric.isMRD_iff]
  simp only [Fintype.card_fin, max_self, min_self, hdim]
  constructor
  · rintro ⟨_, heq⟩
    have hd_eq : dmin = n - 2 := by
      have h3 : 3 = n - dmin + 1 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by simpa [mul_comm] using heq)
      omega
    have hempty : IsEmpty {M : C // M.1.rank = n - 3} := by
      refine ⟨fun ⟨⟨M, hM⟩, hrank⟩ => ?_⟩
      dsimp only at hrank
      by_cases hM0 : M = 0
      · subst hM0
        rw [Matrix.rank_zero] at hrank
        omega
      · have hle := RankMetric.minRankDist_le_rank_of_mem hM hM0
        omega
    exact Nat.card_eq_zero.mpr (Or.inl hempty)
  · intro hcard0
    have : Finite C := Subtype.finite
    have hnot : ¬ Nonempty {M : C // M.1.rank = n - 3} := by
      intro hne_sub
      exact (Nat.card_pos (α := {M : C // M.1.rank = n - 3})).ne' hcard0
    obtain ⟨M, hM, hM0, hMrank⟩ := RankMetric.exists_mem_ne_zero_rank_eq_minRankDist hne
    have hd_ne : dmin ≠ n - 3 := by
      intro heq
      exact hnot ⟨⟨⟨M, hM⟩, hMrank.trans heq⟩⟩
    have hd_eq : dmin = n - 2 := by omega
    refine ⟨hne, ?_⟩
    change 3 * n = n * (n - dmin + 1)
    rw [hd_eq, show n - (n - 2) + 1 = 3 by omega, mul_comm]

end TrinomialCodes

section CountingHelpers

private lemma pow_sub_one_dvd_pow_sub_one {q d n : ℕ} (hdvd : d ∣ n) :
    q ^ d - 1 ∣ q ^ n - 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (q ^ d) 1 k

private lemma mul_div_pow_sub_one {q d n : ℕ} (hdvd : d ∣ n) :
    (q ^ n - 1) * ((q ^ n - 1) / (q ^ d - 1)) = (q ^ n - 1) ^ 2 / (q ^ d - 1) := by
  rw [← Nat.mul_div_assoc _ (pow_sub_one_dvd_pow_sub_one hdvd), sq]

private lemma mul_div_sub_one (q n : ℕ) :
    (q ^ n - 1) * ((q ^ n - 1) / (q - 1)) = (q ^ n - 1) ^ 2 / (q - 1) := by
  simpa using mul_div_pow_sub_one (q := q) (d := 1) (n := n) (one_dvd n)

private lemma natCard_norm_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} (γ : Module.Basis (Fin n) F E) {c : F} (hc : c ≠ 0) :
    Nat.card {a : E // Algebra.norm F a = c} = (Fintype.card F ^ n - 1) / (Fintype.card F - 1) := by
  classical
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have hcardE : Fintype.card E = Fintype.card F ^ n := by
    simpa [hfin] using Module.card_eq_pow_finrank (K := F) (V := E)
  rw [Nat.card_eq_fintype_card, card_norm_eq hc, hcardE]

private lemma natCard_subNorm_eq_one {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 0 < d) (hdn : d ∣ n) :
    Nat.card {a : E // subNorm σ d (n / d) a = 1} =
      (Fintype.card F ^ n - 1) / (Fintype.card F ^ d - 1) := by
  classical
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have h := card_subNorm_eq_one hσ hd (hfin.symm ▸ hdn)
  rw [hfin] at h
  simpa [Nat.card_eq_fintype_card] using h

private lemma natCard_pair_eq_of_unique_snd {α β : Type*} (P : α → Prop) (f : α → β) :
    Nat.card {p : α × β // P p.1 ∧ p.2 = f p.1} = Nat.card {a : α // P a} := by
  refine Nat.card_congr
    { toFun := fun ⟨⟨a, _⟩, ha, _⟩ => ⟨a, ha⟩
      invFun := fun ⟨a, ha⟩ => ⟨(a, f a), ha, rfl⟩
      left_inv := fun ⟨⟨a, b⟩, ha, hb⟩ => by dsimp only at hb; subst hb; rfl
      right_inv := fun ⟨a, ha⟩ => rfl }

private lemma sq_sub_one_div_pos {q n : ℕ} (hq : 1 < q) (hn : 1 ≤ n) :
    0 < (q ^ n - 1) ^ 2 / (q - 1) := by
  have hq1 : 1 ≤ q - 1 := by omega
  have hpow : q ≤ q ^ n := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hle : q - 1 ≤ (q ^ n - 1) ^ 2 := by
    calc q - 1 ≤ q ^ n - 1 := by omega
      _ ≤ (q ^ n - 1) * (q ^ n - 1) := Nat.le_mul_self _
      _ = (q ^ n - 1) ^ 2 := (sq _).symm
  exact Nat.div_pos hle hq1

end CountingHelpers

section Corollaries

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- For $n \in \{4, 5\}$, the trinomial rank-metric code $\mathcal{C}_{3, n, \sigma}$ contains
no codewords of rank $n - 3$. -/
theorem cor_C3n_four_five [Finite F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : n = 4 ∨ n = 5) :
    Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by omega)]
  have hempty :
      IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 p.1 p.2)) = 3} := by
    refine ⟨fun ⟨⟨a, b⟩, hker⟩ => ?_⟩
    dsimp only at hker
    have hlt := prop_d3_le_five hσ (by omega) (by omega) a b
    omega
  rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]

/-- For $n = 6$, the trinomial rank-metric code $\mathcal{C}_{3, 6, \sigma}$ contains exactly
$(q^6 - 1)(q^3 + 1)$ codewords of rank $3$. -/
theorem cor_C3n_six [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : n = 6) :
    Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} =
      (Fintype.card F ^ 6 - 1) * (Fintype.card F ^ 3 + 1) := by
  subst hn
  have : Finite E := Finite.of_equiv (Fin 6 → F) γ.equivFun.symm
  have hfin : Module.finrank F E = 6 := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
  congr 1
  have heq :
      Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 p.1 p.2)) = 3} =
        Nat.card {a : E // subNorm σ 3 (6 / 3) a = 1} := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨a, b⟩, hker⟩ =>
          ⟨a, by
            have h := ((prop_d3_three_or_six_subNorm hσ (Or.inr hfin) a b).mp hker).2
            rwa [hfin] at h⟩
        invFun := fun ⟨a, ha⟩ =>
          ⟨(a, 0), (prop_d3_three_or_six_subNorm hσ (Or.inr hfin) a 0).mpr ⟨rfl, by rwa [hfin]⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hker⟩ => by
          have hb : b = 0 := ((prop_d3_three_or_six_subNorm hσ (Or.inr hfin) a b).mp hker).1
          subst hb; rfl
        right_inv := fun ⟨a, ha⟩ => rfl }
  rw [heq, natCard_subNorm_eq_one γ hσ (by decide) (by decide)]
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hpos : 0 < q ^ 3 - 1 := by
    have : 1 < q ^ 3 := one_lt_pow₀ hq (by decide)
    omega
  have hfac : q ^ 6 - 1 = (q ^ 3 - 1) * (q ^ 3 + 1) := by
    have h1 : 1 ≤ q ^ 3 := by omega
    have h2 : 1 ≤ q ^ 6 := Nat.one_le_pow 6 q (by omega)
    zify [h1, h2]
    ring
  rw [hfac, Nat.mul_div_cancel_left _ hpos]

/-- For $n = 7$, the number of rank-$4$ codewords in $\mathcal{C}_{3, 7, \sigma}$ is $0$ when $q$
is odd and $(q^7 - 1)^2 / (q - 1)$ when $q$ is even; in particular, $\mathcal{C}_{3, 7, \sigma}$
is MRD if and only if $q$ is odd. -/
theorem cor_C3n_seven [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : n = 7) :
    (¬ Even (Fintype.card F) →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} = 0) ∧
    (Even (Fintype.card F) →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} =
        (Fintype.card F ^ 7 - 1) ^ 2 / (Fintype.card F - 1)) ∧
    (RankMetric.IsMRD (trinomialMatrixCode γ σ 3) ↔ ¬ Even (Fintype.card F)) := by
  subst hn
  have : Finite E := Finite.of_equiv (Fin 7 → F) γ.equivFun.symm
  have hfin : Module.finrank F E = 7 := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have hodd : ¬ Even (Fintype.card F) →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 7 - 3} = 0 := by
    intro hne
    rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
    have hempty :
        IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 p.1 p.2)) = 3} :=
      ⟨fun ⟨⟨a, b⟩, hker⟩ => hne ((prop_d3_seven hσ hfin a b).mp hker).2.2⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]
  have heven : Even (Fintype.card F) →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 7 - 3} =
        (Fintype.card F ^ 7 - 1) ^ 2 / (Fintype.card F - 1) := by
    intro hev
    rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
    have hcard :
        Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 p.1 p.2)) = 3} =
          Nat.card {a : E // Algebra.norm F a = 1} := by
      rw [← natCard_pair_eq_of_unique_snd (fun a : E => Algebra.norm F a = 1)
        (fun a : E => -σ (subNorm σ 3 3 a))]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
      rw [prop_d3_seven hσ hfin p.1 p.2]
      simp [hev]
    rw [hcard, natCard_norm_eq γ one_ne_zero, mul_div_sub_one]
  refine ⟨hodd, heven, ?_⟩
  rw [isMRD_trinomialMatrixCode_three_iff γ hσ (by decide)]
  constructor
  · intro hD hev
    have hpos := sq_sub_one_div_pos (q := Fintype.card F) (n := 7) Fintype.one_lt_card (by decide)
    rw [heven hev] at hD
    omega
  · exact hodd

/-- For $n = 8$, the number of rank-$5$ codewords in $\mathcal{C}_{3, 8, \sigma}$ is $0$ when
$q \equiv 1 \pmod 3$, $(q^8 - 1)^2 / (q - 1)$ when $q \equiv 0 \pmod 3$, and
$2 ((q^8 - 1)^2 / (q - 1))$ when $q \equiv 2 \pmod 3$; in particular, $\mathcal{C}_{3, 8, \sigma}$
is MRD if and only if $q \equiv 1 \pmod 3$. -/
theorem cor_C3n_eight [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : n = 8) :
    (Fintype.card F % 3 = 1 →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} = 0) ∧
    (Fintype.card F % 3 = 0 →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} =
        (Fintype.card F ^ 8 - 1) ^ 2 / (Fintype.card F - 1)) ∧
    (Fintype.card F % 3 = 2 →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = n - 3} =
        2 * ((Fintype.card F ^ 8 - 1) ^ 2 / (Fintype.card F - 1))) ∧
    (RankMetric.IsMRD (trinomialMatrixCode γ σ 3) ↔ Fintype.card F % 3 = 1) := by
  subst hn
  classical
  have : Finite E := Finite.of_equiv (Fin 8 → F) γ.equivFun.symm
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank F E = 8 := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have hmod1 : Fintype.card F % 3 = 1 →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 8 - 3} = 0 := by
    intro h1
    rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
    have hempty :
        IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 p.1 p.2)) = 3} :=
      ⟨fun ⟨⟨a, b⟩, hker⟩ => by
        have hq := ((prop_d3_eight hσ hfin a b).mp hker).2.1
        omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]
  have hmod0 : Fintype.card F % 3 = 0 →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 8 - 3} =
        (Fintype.card F ^ 8 - 1) ^ 2 / (Fintype.card F - 1) := by
    intro h0
    have hchar3 : ringChar F = 3 := card_mod_three_eq_zero_iff_ringChar_eq_three.mp h0
    have h3F : (3 : F) = 0 := by
      have := (ringChar.spec F 3).mpr (by rw [hchar3])
      simpa using this
    have h3E : (3 : E) = 0 := by
      have := congrArg (algebraMap F E) h3F
      rwa [map_ofNat, map_zero] at this
    have hroot : ∀ α : E, α ^ 2 + α + 1 = 0 ↔ α = 1 := fun α => by
      constructor
      · intro hα
        have hsq : (α - 1) ^ 2 = 0 := by linear_combination hα - α * h3E
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · rintro rfl
        linear_combination h3E
    rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
    have hcard :
        Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 p.1 p.2)) = 3} =
          Nat.card {a : E // Algebra.norm F a = 1} := by
      rw [← natCard_pair_eq_of_unique_snd (fun a : E => Algebra.norm F a = 1)
        (fun a : E => (-1 : E) / ((σ ^ 6) a * (σ ^ 3) a))]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
      rw [prop_d3_eight hσ hfin p.1 p.2]
      simp [h0, hroot]
    rw [hcard, natCard_norm_eq γ one_ne_zero, mul_div_sub_one]
  have hmod2 : Fintype.card F % 3 = 2 →
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 8 - 3} =
        2 * ((Fintype.card F ^ 8 - 1) ^ 2 / (Fintype.card F - 1)) := by
    intro h2
    have hcardE : Fintype.card E = Fintype.card F ^ 8 := by
      simpa [hfin] using Module.card_eq_pow_finrank (K := F) (V := E)
    have hdvd3 : 3 ∣ Fintype.card Eˣ := by
      rw [Fintype.card_units, hcardE]
      have hmod : Fintype.card F ^ 8 % 3 = 1 := by
        rw [Nat.pow_mod, h2]
      have hpos : 1 ≤ Fintype.card F ^ 8 :=
        Nat.one_le_pow 8 _ (by have := Fintype.one_lt_card (α := F); omega)
      omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd3
    let ω : E := (u : E)
    have hω3 : ω ^ 3 = 1 := by
      have h := pow_orderOf_eq_one u
      rw [hu] at h
      exact congrArg Units.val h
    have hω_ne1 : ω ≠ 1 := by
      intro h
      have hu1 : u = 1 := Units.ext h
      rw [hu1, orderOf_one] at hu
      omega
    have hω_quad : ω ^ 2 + ω + 1 = 0 := by
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    have hω2_quad : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
      linear_combination ω * hω3 + hω_quad
    have hω_ne_sq : ω ≠ ω ^ 2 := by
      intro h
      have hfac : ω * (ω - 1) = 0 := by linear_combination -h
      exact hω_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left u.ne_zero))
    have hroot : ∀ α : E, α ^ 2 + α + 1 = 0 ↔ α = ω ∨ α = ω ^ 2 := fun α => by
      constructor
      · intro hα
        have hfac : (α - ω) * (α - ω ^ 2) = 0 := by
          linear_combination hα - α * hω_quad + hω3
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (sub_eq_zero.mp h2')
      · rintro (rfl | rfl)
        · exact hω_quad
        · exact hω2_quad
    rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
    let Ψ : Bool × {a : E // Algebra.norm F a = 1} →
        {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 3 p.1 p.2)) = 3} :=
      fun ⟨flag, ⟨a, ha⟩⟩ =>
        ⟨(a, -(if flag then ω ^ 2 else ω) / ((σ ^ 6) a * (σ ^ 3) a)),
          (prop_d3_eight hσ hfin a _).mpr
            ⟨ha, Or.inr h2, if flag then ω ^ 2 else ω,
              by cases flag <;> simp [hω_quad, hω2_quad], rfl⟩⟩
    have hΨ_inj : Function.Injective Ψ := by
      rintro ⟨f₁, ⟨a₁, ha₁⟩⟩ ⟨f₂, ⟨a₂, ha₂⟩⟩ heq
      have ha_eq : a₁ = a₂ := congrArg (fun z => z.1.1) heq
      subst ha_eq
      have hb_eq :
          -(if f₁ then ω ^ 2 else ω) / ((σ ^ 6) a₁ * (σ ^ 3) a₁) =
            -(if f₂ then ω ^ 2 else ω) / ((σ ^ 6) a₁ * (σ ^ 3) a₁) :=
        congrArg (fun z => z.1.2) heq
      have ha_ne : a₁ ≠ 0 := by
        intro h0
        rw [h0, Algebra.norm_zero] at ha₁
        exact zero_ne_one ha₁
      have hden : (σ ^ 6) a₁ * (σ ^ 3) a₁ ≠ 0 :=
        mul_ne_zero ((map_ne_zero (σ ^ 6)).mpr ha_ne) ((map_ne_zero (σ ^ 3)).mpr ha_ne)
      have hα_eq : (if f₁ then ω ^ 2 else ω) = if f₂ then ω ^ 2 else ω := by
        apply neg_injective
        exact div_left_inj₀ hden |>.mp hb_eq
      cases f₁ <;> cases f₂
      · rfl
      · exact absurd hα_eq hω_ne_sq
      · exact absurd hα_eq.symm hω_ne_sq
      · rfl
    have hΨ_surj : Function.Surjective Ψ := by
      rintro ⟨⟨a, b⟩, hker⟩
      obtain ⟨hNa, _, α, hα, hb⟩ := (prop_d3_eight hσ hfin a b).mp hker
      rcases (hroot α).mp hα with rfl | rfl
      · exact ⟨⟨false, ⟨a, hNa⟩⟩, by ext <;> simp [Ψ, hb]⟩
      · exact ⟨⟨true, ⟨a, hNa⟩⟩, by ext <;> simp [Ψ, hb]⟩
    rw [← Nat.card_congr (Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      natCard_norm_eq γ one_ne_zero, mul_left_comm, mul_div_sub_one]
  refine ⟨hmod1, hmod0, hmod2, ?_⟩
  rw [isMRD_trinomialMatrixCode_three_iff γ hσ (by decide)]
  constructor
  · intro hD
    have hpos := sq_sub_one_div_pos (q := Fintype.card F) (n := 8) Fintype.one_lt_card (by decide)
    have hcases : Fintype.card F % 3 = 0 ∨ Fintype.card F % 3 = 1 ∨ Fintype.card F % 3 = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · rw [hmod0 h0] at hD; omega
    · exact h1
    · rw [hmod2 h2] at hD; omega
  · exact hmod1

/-- For $5 \le n \le 11$ with $n \ne 8$, the trinomial rank-metric code $\mathcal{C}_{4, n, \sigma}$
contains no codewords of rank $n - 4$. -/
theorem cor_C4n_five_to_eleven [Finite F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : 5 ≤ n ∧ n ≤ 11 ∧ n ≠ 8) :
    Nat.card {M : trinomialMatrixCode γ σ 4 // M.1.rank = n - 4} = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by omega)]
  have hempty :
      IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 p.1 p.2)) = 4} :=
    ⟨fun ⟨⟨a, b⟩, hker⟩ => by
      dsimp only at hker
      have hlt := prop_d4_le_eleven hσ (by omega) (by omega) (by omega) a b
      omega⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]

/-- For $n \in \{8, 12\}$, the trinomial rank-metric code $\mathcal{C}_{4, n, \sigma}$ contains
exactly $(q^n - 1)^2 / (q^4 - 1)$ codewords of rank $n - 4$. -/
theorem cor_C4n_eight_twelve [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : n = 8 ∨ n = 12) :
    Nat.card {M : trinomialMatrixCode γ σ 4 // M.1.rank = n - 4} =
      (Fintype.card F ^ n - 1) ^ 2 / (Fintype.card F ^ 4 - 1) := by
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have hdvd : 4 ∣ n := by rcases hn with rfl | rfl <;> decide
  have h4n : 4 < n := by omega
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) h4n]
  have hcard :
      Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 p.1 p.2)) = 4} =
        Nat.card {a : E // subNorm σ 4 (n / 4) a = 1} := by
    have hdisj : Module.finrank F E = 4 ∨ Module.finrank F E = 8 ∨ Module.finrank F E = 12 := by
      omega
    refine Nat.card_congr
      { toFun := fun ⟨⟨a, b⟩, hker⟩ =>
          ⟨a, by
            have h := ((prop_d4_four_eight_twelve_subNorm hσ hdisj a b).mp hker).2
            rwa [hfin] at h⟩
        invFun := fun ⟨a, ha⟩ =>
          ⟨(a, 0),
            (prop_d4_four_eight_twelve_subNorm hσ hdisj a 0).mpr ⟨rfl, by rwa [hfin]⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hker⟩ => by
          have hb := ((prop_d4_four_eight_twelve_subNorm hσ hdisj a b).mp hker).1
          subst hb; rfl
        right_inv := fun ⟨a, ha⟩ => rfl }
  rw [hcard, natCard_subNorm_eq_one γ hσ (by decide) hdvd, mul_div_pow_sub_one hdvd]

/-- For $n = 13$, the number of rank-$9$ codewords in $\mathcal{C}_{4, 13, \sigma}$ is $0$ if
$q \not\equiv 0 \pmod 3$, and $(q^{13} - 1)^2 / (q - 1)$ otherwise. -/
theorem cor_C4n_thirteen [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : n = 13) :
    Nat.card {M : trinomialMatrixCode γ σ 4 // M.1.rank = n - 4} =
      if Fintype.card F % 3 ≠ 0 then 0
      else (Fintype.card F ^ 13 - 1) ^ 2 / (Fintype.card F - 1) := by
  subst hn
  have : Finite E := Finite.of_equiv (Fin 13 → F) γ.equivFun.symm
  have hfin : Module.finrank F E = 13 := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
  split_ifs with hmod
  · have hchar : ringChar F ≠ 3 := fun h3 =>
      hmod (card_mod_three_eq_zero_iff_ringChar_eq_three.mpr h3)
    have hempty :
        IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 p.1 p.2)) = 4} :=
      ⟨fun ⟨⟨a, b⟩, hker⟩ => hchar ((prop_d4_thirteen hσ hfin a b).mp hker).2.2⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]
  · have hchar : ringChar F = 3 :=
      card_mod_three_eq_zero_iff_ringChar_eq_three.mp (not_not.mp hmod)
    have hcard :
        Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 p.1 p.2)) = 4} =
          Nat.card {a : E // Algebra.norm F a = -1} := by
      rw [← natCard_pair_eq_of_unique_snd (fun a : E => Algebra.norm F a = -1)
        (fun a : E => -σ (subNorm σ 4 4 a))]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
      rw [prop_d4_thirteen hσ hfin p.1 p.2]
      simp [hchar]
    rw [hcard, natCard_norm_eq γ (neg_ne_zero.mpr one_ne_zero), mul_div_sub_one]

/-- For $n = 15$, the number of rank-$11$ codewords in $\mathcal{C}_{4, 15, \sigma}$ is $0$ if $q$
is odd, and $(q^{15} - 1)^2 / (q - 1)$ otherwise. -/
theorem cor_C4n_fifteen [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (hn : n = 15) :
    Nat.card {M : trinomialMatrixCode γ σ 4 // M.1.rank = n - 4} =
      if ¬ Even (Fintype.card F) then 0
      else (Fintype.card F ^ 15 - 1) ^ 2 / (Fintype.card F - 1) := by
  subst hn
  have : Finite E := Finite.of_equiv (Fin 15 → F) γ.equivFun.symm
  have hfin : Module.finrank F E = 15 := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by decide) (by decide)]
  split_ifs with hev
  · have hcard :
        Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 p.1 p.2)) = 4} =
          Nat.card {a : E // Algebra.norm F a = 1} := by
      rw [← natCard_pair_eq_of_unique_snd (fun a : E => Algebra.norm F a = 1)
        (fun a : E => ((σ ^ 4) a * (σ ^ 8) a * (σ ^ 12) a)⁻¹)]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
      rw [prop_d4_fifteen hσ hfin p.1 p.2]
      simp [hev]
    rw [hcard, natCard_norm_eq γ one_ne_zero, mul_div_sub_one]
  · have hempty :
        IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ 4 p.1 p.2)) = 4} :=
      ⟨fun ⟨⟨a, b⟩, hker⟩ => hev ((prop_d4_fifteen hσ hfin a b).mp hker).2.2⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]

/-- For $3 \le d < n \le d(d - 1)$ with $d \nmid n$, the trinomial rank-metric code
$\mathcal{C}_{d, n, \sigma}$ contains no codewords of rank $n - d$. -/
theorem cor_Cdn_not_dvd [Finite F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 3 ≤ d)
    (hdn : d < n) (hn : n ≤ d * (d - 1)) (hndvd : ¬ d ∣ n) :
    Nat.card {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by omega) hdn]
  have hempty :
      IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ d p.1 p.2)) = d} :=
    ⟨fun ⟨⟨a, b⟩, hker⟩ => by
      dsimp only at hker
      have hlt := mainMcG_part_a hσ hd (hfin.symm ▸ hn) (hfin.symm ▸ hndvd) a b
      omega⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]

/-- For $3 \le d < n \le d(d - 1)$ with $d \mid n$, the trinomial rank-metric code
$\mathcal{C}_{d, n, \sigma}$ contains exactly $(q^n - 1)^2 / (q^d - 1)$ codewords of rank
$n - d$. -/
theorem cor_Cdn_dvd [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 3 ≤ d)
    (hdn : d < n) (hn : n ≤ d * (d - 1)) (hdvd : d ∣ n) :
    Nat.card {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} =
      (Fintype.card F ^ n - 1) ^ 2 / (Fintype.card F ^ d - 1) := by
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by omega) hdn]
  have hcard :
      Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ d p.1 p.2)) = d} =
        Nat.card {a : E // subNorm σ d (n / d) a = 1} := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨a, b⟩, hker⟩ =>
          ⟨a, by
            have h := ((mainMcG_part_b hσ hd (hfin.symm ▸ hn) (hfin.symm ▸ hdvd) a b).mp hker).2
            rwa [hfin] at h⟩
        invFun := fun ⟨a, ha⟩ =>
          ⟨(a, 0),
            (mainMcG_part_b hσ hd (hfin.symm ▸ hn) (hfin.symm ▸ hdvd) a 0).mpr
              ⟨rfl, by rwa [hfin]⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hker⟩ => by
          have hb := ((mainMcG_part_b hσ hd (hfin.symm ▸ hn) (hfin.symm ▸ hdvd) a b).mp hker).1
          subst hb; rfl
        right_inv := fun ⟨a, ha⟩ => rfl }
  rw [hcard, natCard_subNorm_eq_one γ hσ (by omega) hdvd, mul_div_pow_sub_one hdvd]

/-- For $3 \le d$ and $n = d(d - 1) + 1$, the number of rank-$(n - d)$ codewords in
$\mathcal{C}_{d, n, \sigma}$ is $0$ if $d - 1$ is not a power of $\mathrm{char}(F)$, and
$(q^n - 1)^2 / (q - 1)$ otherwise. -/
theorem cor_Cdn_plus_one [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 3 ≤ d) (hn : n = d * (d - 1) + 1) :
    (¬ (∃ e : ℕ, d - 1 = (ringChar F) ^ e) →
      Nat.card {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} = 0) ∧
    ((∃ e : ℕ, d - 1 = (ringChar F) ^ e) →
      Nat.card {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} =
        (Fintype.card F ^ n - 1) ^ 2 / (Fintype.card F - 1)) := by
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have hdn : d < n := by
    have hmul : d * 2 ≤ d * (d - 1) := Nat.mul_le_mul_left d (by omega)
    omega
  constructor
  · intro hnot
    rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by omega) hdn]
    have hempty :
        IsEmpty {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ d p.1 p.2)) = d} :=
      ⟨fun ⟨⟨a, b⟩, hker⟩ => hnot ((mainMcG_part_c hσ hd (hfin.trans hn) a b).mp hker).2.2⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), mul_zero]
  · intro hpow
    rw [card_weight_sub_eq_mul_card_maxKer γ hσ (by omega) hdn]
    have hcard :
        Nat.card {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ d p.1 p.2)) = d} =
          Nat.card {a : E // Algebra.norm F a = (-1 : F) ^ (d - 1)} := by
      rw [← natCard_pair_eq_of_unique_snd (fun a : E => Algebra.norm F a = (-1 : F) ^ (d - 1))
        (fun a : E => -σ (subNorm σ d d a))]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
      rw [mainMcG_part_c hσ hd (hfin.trans hn) p.1 p.2]
      simp [hpow]
    rw [hcard, natCard_norm_eq γ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), mul_div_sub_one]

/-- For $n = d^2 - 1$ with $d = 2^e$ ($e \ge 1$) and even $q$, the trinomial rank-metric code
$\mathcal{C}_{d, n, \sigma}$ contains at least $(q^n - 1)^2 / (q - 1)$ codewords of rank
$n - d$. -/
theorem cor_Cdn_sq_sub_one [Fintype F] {n : ℕ} (γ : Module.Basis (Fin n) F E) {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : ∃ e : ℕ, 1 ≤ e ∧ d = 2 ^ e)
    (hn : n = d * d - 1) (hev : Even (Fintype.card F)) :
    (Fintype.card F ^ n - 1) ^ 2 / (Fintype.card F - 1) ≤
      Nat.card {M : trinomialMatrixCode γ σ d // M.1.rank = n - d} := by
  classical
  have : Finite E := Finite.of_equiv (Fin n → F) γ.equivFun.symm
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank F E = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis γ
  have hd2 : 2 ≤ d := by
    obtain ⟨e, he1, rfl⟩ := hd
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
  have hn_alt : Module.finrank F E = d * (d - 1) + (d - 1) := by
    rw [hfin, hn]
    have h1 : 1 ≤ d := by omega
    have h2 : 1 ≤ d * d := by nlinarith
    zify [h1, h2]
    ring
  have hdn : d < n := by
    rw [hn]
    have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
    omega
  rw [card_weight_sub_eq_mul_card_maxKer γ hσ hd2 hdn, ← mul_div_sub_one,
    ← natCard_norm_eq γ one_ne_zero]
  refine Nat.mul_le_mul_left _ ?_
  have hchar : ringChar F = 2 := even_card_iff_ringChar_eq_two.mp hev
  let ι : {a : E // Algebra.norm F a = 1} →
      {p : E × E // Module.finrank F (LinearMap.ker (sigmaTrinomial σ d p.1 p.2)) = d} :=
    fun ⟨a, ha⟩ =>
      ⟨(a, ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹),
        finrank_ker_sigmaTrinomial_eq_of_newFamily hσ hd hn_alt hchar ha rfl⟩
  have hι_inj : Function.Injective ι := fun ⟨a₁, _⟩ ⟨a₂, _⟩ h =>
    Subtype.ext (congrArg (fun z => z.1.1) h)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective ι hι_inj

/-- Boundary counterexample at $n = d$: over $F = \mathbb{F}_2$, $E = \mathbb{F}_8$ with $d = n = 3$
and $\sigma$ the Frobenius generator, all hypotheses $d \le n \le d(d - 1)$ and $d \mid n$ hold,
yet the number of weight-$(n - d) = 0$ codewords in $\mathcal{C}_{3, 3, \sigma}$ is $1$ (the zero
matrix alone), whereas $(q^n - 1)^2 / (q^d - 1) = 7$. -/
theorem cor_Cdn_dvd_eq_counterexample :
    ∃ (σ : GaloisField 2 3 ≃ₐ[ZMod 2] GaloisField 2 3)
      (γ : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3)),
      IsGalGenerator (ZMod 2) (GaloisField 2 3) σ ∧
      Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
      3 ≤ 3 * (3 - 1) ∧ 3 ∣ 3 ∧
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 3 - 3} = 1 ∧
      Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 3 - 3} ≠
        (Fintype.card (ZMod 2) ^ 3 - 1) ^ 2 / (Fintype.card (ZMod 2) ^ 3 - 1) := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let σ := frobeniusAlgEquiv (ZMod 2) (GaloisField 2 3)
  have hgen : IsGalGenerator (ZMod 2) (GaloisField 2 3) σ := isGalGenerator_frobeniusAlgEquiv
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  let γ : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3) hfin
  have huniq : Unique {M : trinomialMatrixCode γ σ 3 // M.1.rank = 3 - 3} :=
    { default := ⟨0, by simp⟩
      uniq := fun ⟨⟨M, hM⟩, hrank⟩ => by
        simp only [Nat.sub_self] at hrank
        have hM0 : M = 0 := by
          obtain ⟨f, _, rfl⟩ := (mem_trinomialMatrixCode_iff γ σ 3 M).mp hM
          rw [rank_toMatrix_eq_sub_finrank_ker γ f] at hrank
          have hker_le : Module.finrank (ZMod 2) (LinearMap.ker f) ≤ 3 :=
            (Submodule.finrank_le _).trans_eq hfin
          have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker f) =
              Module.finrank (ZMod 2) (GaloisField 2 3) := by omega
          have hker_top : LinearMap.ker f = ⊤ := Submodule.eq_top_of_finrank_eq hker_eq
          have hf0 : f = 0 := LinearMap.ker_eq_top.mp hker_top
          simp [hf0]
        ext1; exact Subtype.ext hM0 }
  have hcard1 : Nat.card {M : trinomialMatrixCode γ σ 3 // M.1.rank = 3 - 3} = 1 :=
    Nat.card_unique
  refine ⟨σ, γ, hgen, hfin, by decide, dvd_refl 3, hcard1, ?_⟩
  rw [hcard1, ZMod.card]
  decide

end Corollaries

end Papers.arxiv_2012_14861
