module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.CRManifold.KoranyiInversion
public import Papers.arxiv_2012_02694.HeisenbergModulus

/-!
# CR Pullback Covariance of Quadratic-Differential Operators on the Heisenberg Group

Heisenberg quadratic-differential pullback, CR jet identities, pullback covariance laws for
`heisenbergD2Prime`, `heisenbergD2DoublePrime`, and `heisenbergB2`, and benchmark Examples 1 and 3
from Section 1.1 of Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in
the Heisenberg group* (`arXiv:2012.02694`, `main.tex` lines 183–186, 214–221; source discrepancies:
None).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation "MDiffC" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ)

/-! ### Regularity Helpers for Left-Invariant CR Operators on Open Subsets -/

private lemma ofReal_norm_sq (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
private lemma mdiff_star {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p) :
    MDiffC (fun x ↦ star (f x)) p :=
  (Complex.conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hf
private lemma mdiff_conj {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p) :
    MDiffC ((starRingEnd ℂ) ∘ f) p := mdiff_star hf
private lemma mdiff_add {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p)
    (hg : MDiffC g p) : MDiffC (fun x ↦ f x + g x) p :=
  (contDiff_add.contMDiff.mdifferentiable one_ne_zero _).comp p (hf.prodMk_space hg)
private lemma mdiff_mul {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p)
    (hg : MDiffC g p) : MDiffC (fun x ↦ f x * g x) p :=
  (contDiff_mul.contMDiff.mdifferentiable one_ne_zero _).comp p (hf.prodMk_space hg)
private lemma mdiff_const_mul (c : ℂ) {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffC f p) : MDiffC (fun x ↦ c * f x) p := mdiff_mul mdifferentiableAt_const hf
private lemma mdiff_sq {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p) :
    MDiffC (fun x ↦ f x ^ 2) p := by simpa only [sq] using mdiff_mul hf hf
private lemma mdiff_div {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p)
    (hg : MDiffC g p) (hgp : g p ≠ 0) : MDiffC (fun x ↦ f x / g x) p := by
  have hinv : MDiffC (fun x ↦ (g x)⁻¹) p := ((((differentiableAt_id (𝕜 := ℂ) (x := g p)).inv
    hgp).restrictScalars ℝ).mdifferentiableAt).comp p hg
  simpa only [div_eq_mul_inv] using mdiff_mul hf hinv
private lemma contMDiffOn_cmul {U : Set (CRHeisenberg 1)} {k : ℕ∞ω} {f g : CRHeisenberg 1 → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) (hg : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k g U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k (fun x ↦ f x * g x) U :=
  (contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)
private lemma contMDiffOn_cconst_mul (c : ℂ) {U : Set (CRHeisenberg 1)} {k : ℕ∞ω}
    {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k (fun x ↦ c * f x) U := contMDiffOn_cmul contMDiffOn_const hf
private lemma contMDiffOn_star {U : Set (CRHeisenberg 1)} {k : ℕ∞ω} {f : CRHeisenberg 1 → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k (fun x ↦ star (f x)) U :=
  (Complex.conjCLE.contDiff.of_le le_top).contMDiff.comp_contMDiffOn hf
private lemma crZ1_sq {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p) :
    CRHeisenberg.crZ1 (fun x ↦ f x ^ 2) p = 2 * f p * CRHeisenberg.crZ1 f p := by
  simp only [sq]; rw [CRHeisenberg.crZ1_mul hf hf]; ring
private lemma crZBar1_sq {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p) :
    CRHeisenberg.crZBar1 (fun x ↦ f x ^ 2) p = 2 * f p * CRHeisenberg.crZBar1 f p := by
  simp only [sq]; rw [CRHeisenberg.crZBar1_mul hf hf]; ring
private lemma vertTC_sq {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p) :
    CRHeisenberg.vertTC (fun x ↦ f x ^ 2) p = 2 * f p * CRHeisenberg.vertTC f p := by
  simp only [sq]; rw [CRHeisenberg.vertTC_mul hf hf]; ring

private lemma contMDiffOn_euclidVecDeriv {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {m k : ℕ∞ω}
    (hmk : m + 1 ≤ k) {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U)
    {W : Euclid3 → Euclid3} (hW : ContDiff ℝ ω W) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) m (fun p ↦ fderiv ℝ (f ∘ (CRHeisenberg.euclidCoords 1).symm)
      (CRHeisenberg.euclidCoords 1 p) (W (CRHeisenberg.euclidCoords 1 p))) U := by
  let V : Set Euclid3 := CRHeisenberg.euclidCoords 1 '' U
  have hV : IsOpen V := (CRHeisenberg.euclidCoords 1).isOpenMap U hU
  have hfE : ContDiffOn ℝ k (f ∘ (CRHeisenberg.euclidCoords 1).symm) V := by
    rintro _ ⟨p, hp, rfl⟩; exact ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
      (hf.contMDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  have hgW := (hfE.fderiv_of_isOpen hV hmk).clm_apply (hW.contDiffOn.of_le le_top)
  intro p hp; refine ContMDiffAt.contMDiffWithinAt
    ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mpr ?_)
  exact (hgW.contDiffAt (hV.mem_nhds ⟨p, hp, rfl⟩)).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ by
      dsimp only [Function.comp_apply]; rw [(CRHeisenberg.euclidCoords 1).apply_symm_apply v])

private lemma mdiff_of_contMDiffOn_succ {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {m k : ℕ∞ω}
    (hmk : m + 1 ≤ k) {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U)
    {p : CRHeisenberg 1} (hp : p ∈ U) : MDiffC f p :=
  ((hf.contMDiffAt (hU.mem_nhds hp)).of_le (((zero_add (1 : ℕ∞ω)).symm ▸
    add_le_add_left (bot_le : (0 : ℕ∞ω) ≤ m) 1).trans hmk)).mdifferentiableAt one_ne_zero

/-- Smoothness of `CRHeisenberg.leftXC 0 f` on an open set `U` when `m + 1 ≤ k`. -/
theorem contMDiffOn_leftXC_zero {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {m k : ℕ∞ω}
    (hmk : m + 1 ≤ k) {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) m (CRHeisenberg.leftXC 0 f) U := by
  let WX : Euclid3 → Euclid3 := fun v ↦ EuclideanSpace.single (0 : Fin 3) 1 +
    (2 * v 1) • EuclideanSpace.single (2 : Fin 3) 1
  have hWX : ContDiff ℝ ω WX := contDiff_const.add
    ((contDiff_const.mul (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff).smul contDiff_const)
  refine (contMDiffOn_euclidVecDeriv hU hmk hf hWX).congr fun p hp ↦ ?_
  rw [CRHeisenberg.leftXC_zero_eq_fderiv_euclidCoords (mdiff_of_contMDiffOn_succ hU hmk hf hp)]
  simp [WX, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_one_one, Complex.real_smul]

/-- Smoothness of `CRHeisenberg.leftYC 0 f` on an open set `U` when `m + 1 ≤ k`. -/
theorem contMDiffOn_leftYC_zero {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {m k : ℕ∞ω}
    (hmk : m + 1 ≤ k) {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) m (CRHeisenberg.leftYC 0 f) U := by
  let WY : Euclid3 → Euclid3 := fun v ↦ EuclideanSpace.single (1 : Fin 3) 1 -
    (2 * v 0) • EuclideanSpace.single (2 : Fin 3) 1
  have hWY : ContDiff ℝ ω WY := contDiff_const.sub
    ((contDiff_const.mul (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff).smul contDiff_const)
  refine (contMDiffOn_euclidVecDeriv hU hmk hf hWY).congr fun p hp ↦ ?_
  rw [CRHeisenberg.leftYC_zero_eq_fderiv_euclidCoords (mdiff_of_contMDiffOn_succ hU hmk hf hp)]
  simp [WY, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_one_zero, Complex.real_smul]

/-- Smoothness of `CRHeisenberg.vertTC f` on an open set `U` when `m + 1 ≤ k`. -/
theorem contMDiffOn_vertTC {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {m k : ℕ∞ω}
    (hmk : m + 1 ≤ k) {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) m (CRHeisenberg.vertTC f) U :=
  (contMDiffOn_euclidVecDeriv hU hmk hf
    (contDiff_const (c := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr fun _ hp ↦
    CRHeisenberg.vertTC_eq_fderiv_euclidCoords (mdiff_of_contMDiffOn_succ hU hmk hf hp)

/-- Smoothness of `CRHeisenberg.crZ1 f` on an open set `U` when `m + 1 ≤ k`. -/
theorem contMDiffOn_crZ1 {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {m k : ℕ∞ω}
    (hmk : m + 1 ≤ k) {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) m (CRHeisenberg.crZ1 f) U :=
  contMDiffOn_cconst_mul 2⁻¹ ((contMDiffOn_leftXC_zero hU hmk hf).sub
    (contMDiffOn_cconst_mul Complex.I (contMDiffOn_leftYC_zero hU hmk hf)))

/-- Smoothness of `CRHeisenberg.crZBar1 f` on an open set `U` when `m + 1 ≤ k`. -/
theorem contMDiffOn_crZBar1 {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {m k : ℕ∞ω}
    (hmk : m + 1 ≤ k) {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) m (CRHeisenberg.crZBar1 f) U :=
  contMDiffOn_cconst_mul 2⁻¹ ((contMDiffOn_leftXC_zero hU hmk hf).add
    (contMDiffOn_cconst_mul Complex.I (contMDiffOn_leftYC_zero hU hmk hf)))

/-! ### CR Pullback of a Heisenberg Quadratic Differential -/

/-- The **CR pullback** `g^* [q dz²]_ω = [(q ∘ g) (Z g₁)² dz²]_ω` of a Heisenberg quadratic
differential `q : CRHeisenberg 1 → ℂ` along `g : CRHeisenberg 1 → CRHeisenberg 1`. -/
def heisenbergQDPullback (g : CRHeisenberg 1 → CRHeisenberg 1) (q : CRHeisenberg 1 → ℂ)
    (p : CRHeisenberg 1) : ℂ := q (g p) * (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p) ^ 2
/-- Definitional unfolding of `heisenbergQDPullback`. -/
theorem heisenbergQDPullback_def (g : CRHeisenberg 1 → CRHeisenberg 1) (q : CRHeisenberg 1 → ℂ) :
    heisenbergQDPullback g q =
      fun p ↦ q (g p) * (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p) ^ 2 := rfl
@[simp] theorem heisenbergQDPullback_apply (g : CRHeisenberg 1 → CRHeisenberg 1)
    (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : heisenbergQDPullback g q p =
      q (g p) * (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p) ^ 2 := rfl
@[simp, grind =] theorem heisenbergQDPullback_zero (g : CRHeisenberg 1 → CRHeisenberg 1) :
    heisenbergQDPullback g 0 = 0 := by ext p; simp
@[simp, grind =] theorem heisenbergQDPullback_neg (g : CRHeisenberg 1 → CRHeisenberg 1)
    (q : CRHeisenberg 1 → ℂ) : heisenbergQDPullback g (-q) = -heisenbergQDPullback g q := by
  ext p; simp
/-- Pulling back along the identity map leaves every quadratic differential unchanged. -/
@[simp, grind =] theorem heisenbergQDPullback_id (q : CRHeisenberg 1 → ℂ) :
    heisenbergQDPullback id q = q := by ext p; simp

/-- Germ invariance of `heisenbergQDPullback` at a point `p`. -/
theorem heisenbergQDPullback_congr_nhds {g₁ g₂ : CRHeisenberg 1 → CRHeisenberg 1}
    {q₁ q₂ : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hg : g₁ =ᶠ[𝓝 p] g₂)
    (hq : q₁ (g₁ p) = q₂ (g₂ p)) : heisenbergQDPullback g₁ q₁ p = heisenbergQDPullback g₂ q₂ p := by
  have hz : CRHeisenberg.zCoord ∘ g₁ =ᶠ[𝓝 p] CRHeisenberg.zCoord ∘ g₂ :=
    hg.mono fun _ hx ↦ congrArg CRHeisenberg.zCoord hx
  simp only [heisenbergQDPullback_apply, hq, CRHeisenberg.crZ1_def, hz.crZ_eq 0]

/-- Contravariant composition `(f ∘ g)^* q = g^* (f^* q)` for analytic CR maps between open sets. -/
theorem heisenbergQDPullback_comp {U V : Set (CRHeisenberg 1)} (hU : IsOpen U) (hV : IsOpen V)
    {g f : CRHeisenberg 1 → CRHeisenberg 1} (hmaps : MapsTo g U V)
    (hg : CRHeisenberg.IsAnalyticCRMapOn U g) (hf : CRHeisenberg.IsAnalyticCRMapOn V f)
    (q : CRHeisenberg 1 → ℂ) {p : CRHeisenberg 1} (hp : p ∈ U) :
    heisenbergQDPullback (f ∘ g) q p = heisenbergQDPullback g (heisenbergQDPullback f q) p := by
  have hzf_diff : MDiffC (CRHeisenberg.zCoord ∘ f) (g p) :=
    ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero _).comp (g p)
      ((hf.1.contMDiffAt (hV.mem_nhds (hmaps hp))).mdifferentiableAt one_ne_zero)
  simp only [heisenbergQDPullback_apply, Function.comp_apply,
    show CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ (f ∘ g)) p = _ from hg.crZ1_comp hU hp hzf_diff]
  ring

/-! ### Product and Square Identities for the Three Heisenberg Operators -/

/-- Weighted derivation law `B_{2,H}(f g) = ‖g‖² B_{2,H}(f) + ‖f‖² B_{2,H}(g)` at `p`. -/
theorem heisenbergB2_mul {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p)
    (hg : MDiffC g p) : heisenbergB2 (fun x ↦ f x * g x) p =
      (‖g p‖ ^ 2 : ℂ) * heisenbergB2 f p + (‖f p‖ ^ 2 : ℂ) * heisenbergB2 g p := by
  have hconj : ((starRingEnd ℂ) ∘ fun x ↦ f x * g x) =
      fun x ↦ ((starRingEnd ℂ) ∘ f) x * ((starRingEnd ℂ) ∘ g) x := by ext x; simp
  rw [heisenbergB2_eq_of_mdifferentiableAt (mdiff_mul hf hg),
    heisenbergB2_eq_of_mdifferentiableAt hf, heisenbergB2_eq_of_mdifferentiableAt hg, hconj,
    CRHeisenberg.crZBar1_mul (mdiff_conj hf) (mdiff_conj hg), CRHeisenberg.crZBar1_mul hf hg,
    ofReal_norm_sq, ofReal_norm_sq]
  simp only [Function.comp_apply, star_mul', Complex.star_def]; ring

/-- Factorization of `heisenbergB2` on a square `ψ²`. -/
theorem heisenbergB2_sq {ψ : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hψ : MDiffC ψ p) :
    heisenbergB2 (fun x ↦ ψ x ^ 2) p = 2 * ψ p * star (ψ p) *
      (2 * star (ψ p) * CRHeisenberg.crZBar1 ψ p +
        ψ p * CRHeisenberg.crZBar1 (fun x ↦ star (ψ x)) p) := by
  rw [show (fun x ↦ ψ x ^ 2) = fun x ↦ ψ x * ψ x from funext fun x ↦ sq (ψ x),
    heisenbergB2_mul hψ hψ, heisenbergB2_eq_of_mdifferentiableAt hψ, ofReal_norm_sq]
  change _ = 2 * ψ p * (starRingEnd ℂ) (ψ p) * (2 * (starRingEnd ℂ) (ψ p) *
    CRHeisenberg.crZBar1 ψ p + ψ p * CRHeisenberg.crZBar1 ((starRingEnd ℂ) ∘ ψ) p)
  simp only [Complex.star_def]; ring

private lemma crZBar1_mul_eventuallyEq {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f g : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 f U)
    (hg : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 g U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    (CRHeisenberg.crZBar1 (fun x ↦ f x * g x) =ᶠ[𝓝 p]
        fun x ↦ f x * CRHeisenberg.crZBar1 g x + g x * CRHeisenberg.crZBar1 f x) ∧
      MDiffC f p ∧ MDiffC g p ∧ MDiffC (CRHeisenberg.crZBar1 f) p ∧
      MDiffC (CRHeisenberg.crZBar1 g) p := by
  have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  exact ⟨eventually_of_mem (hU.mem_nhds hp) fun _ hx ↦ CRHeisenberg.crZBar1_mul
      (mdiff_of_contMDiffOn_succ hU h12 hf hx) (mdiff_of_contMDiffOn_succ hU h12 hg hx),
    mdiff_of_contMDiffOn_succ hU h12 hf hp, mdiff_of_contMDiffOn_succ hU h12 hg hp,
    ((contMDiffOn_crZBar1 hU h12 hf).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero,
    ((contMDiffOn_crZBar1 hU h12 hg).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero⟩

/-- Product expansion of `heisenbergD2DoublePrime` on `C^2` functions on an open set `U`. -/
theorem heisenbergD2DoublePrime_mul {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f g : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 f U)
    (hg : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 g U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    heisenbergD2DoublePrime (fun x ↦ f x * g x) p =
      f p ^ 2 * heisenbergD2DoublePrime g p + g p ^ 2 * heisenbergD2DoublePrime f p +
        2 * f p * g p * CRHeisenberg.crZBar1 f p * CRHeisenberg.crZBar1 g p := by
  obtain ⟨hzb_eq, hdf, hdg, hdzbf, hdzbg⟩ := crZBar1_mul_eventuallyEq hU hf hg hp
  rw [heisenbergD2DoublePrime_apply, heisenbergD2DoublePrime_apply, heisenbergD2DoublePrime_apply,
    CRHeisenberg.crZBar1_def, hzb_eq.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1,
    hzb_eq.self_of_nhds, CRHeisenberg.crZBar1_add (mdiff_mul hdf hdzbg) (mdiff_mul hdg hdzbf),
    CRHeisenberg.crZBar1_mul hdf hdzbg, CRHeisenberg.crZBar1_mul hdg hdzbf]
  simp only [CRHeisenberg.crZBar1_def]; ring

/-- Factorization `D''_{2,H}(ψ²) = 4 ψ³ Z̄² ψ` for a `C^2` function `ψ` on an open set `U`. -/
theorem heisenbergD2DoublePrime_sq {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {ψ : CRHeisenberg 1 → ℂ} (hψ : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 ψ U)
    {p : CRHeisenberg 1} (hp : p ∈ U) : heisenbergD2DoublePrime (fun x ↦ ψ x ^ 2) p =
      4 * ψ p ^ 3 * CRHeisenberg.crZBar1 (CRHeisenberg.crZBar1 ψ) p := by
  rw [show (fun x ↦ ψ x ^ 2) = fun x ↦ ψ x * ψ x from funext fun x ↦ sq (ψ x),
    heisenbergD2DoublePrime_mul hU hψ hψ hp, heisenbergD2DoublePrime_apply]; ring

/-- Product expansion of `heisenbergD2Prime` on `C^2` functions on an open set `U`. -/
theorem heisenbergD2Prime_mul {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f g : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 f U)
    (hg : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 g U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    heisenbergD2Prime (fun x ↦ f x * g x) p =
      f p ^ 2 * heisenbergD2Prime g p + g p ^ 2 * heisenbergD2Prime f p +
        f p * g p * (CRHeisenberg.crZ1 f p * CRHeisenberg.crZBar1 g p +
          CRHeisenberg.crZ1 g p * CRHeisenberg.crZBar1 f p) := by
  obtain ⟨hzb_eq, hdf, hdg, hdzbf, hdzbg⟩ := crZBar1_mul_eventuallyEq hU hf hg hp
  rw [heisenbergD2Prime_apply, heisenbergD2Prime_apply, heisenbergD2Prime_apply,
    CRHeisenberg.crZ1_def, hzb_eq.crZ_eq 0, CRHeisenberg.crZ_eq_crZ1, hzb_eq.self_of_nhds,
    CRHeisenberg.crZ1_mul hdf hdg, CRHeisenberg.vertTC_mul hdf hdg,
    CRHeisenberg.crZ1_add (mdiff_mul hdf hdzbg) (mdiff_mul hdg hdzbf),
    CRHeisenberg.crZ1_mul hdf hdzbg, CRHeisenberg.crZ1_mul hdg hdzbf]
  simp only [CRHeisenberg.crZ1_def]; ring

/-- Factorization `D'_{2,H}(ψ²) = 4 ψ³ (Z Z̄ ψ - 2 i T ψ)` for `C^2` `ψ` on an open set `U`. -/
theorem heisenbergD2Prime_sq {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {ψ : CRHeisenberg 1 → ℂ} (hψ : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 ψ U)
    {p : CRHeisenberg 1} (hp : p ∈ U) : heisenbergD2Prime (fun x ↦ ψ x ^ 2) p =
      4 * ψ p ^ 3 * (CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 ψ) p -
        2 * Complex.I * CRHeisenberg.vertTC ψ p) := by
  rw [show (fun x ↦ ψ x ^ 2) = fun x ↦ ψ x * ψ x from funext fun x ↦ sq (ψ x),
    heisenbergD2Prime_mul hU hψ hψ hp, heisenbergD2Prime_apply]; ring

/-! ### Fundamental CR Jet Identities -/

/-- For a `C^2` CR function `f` on an open set `U`, `Z̄(Z f) = 2 i T f` on `U`. -/
theorem crZBar1_crZ1_of_isAnalyticCRFunctionOn {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f : CRHeisenberg 1 → ℂ} (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U f)
    (hf2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 f U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    CRHeisenberg.crZBar1 (CRHeisenberg.crZ1 f) p = 2 * Complex.I * CRHeisenberg.vertTC f p := by
  have hcomm := CRHeisenberg.crZ1_crZBar1_sub_crZBar1_crZ1 (hf2.contMDiffAt (hU.mem_nhds hp))
  have hzb : CRHeisenberg.crZBar1 f =ᶠ[𝓝 p] fun _ ↦ 0 :=
    eventually_of_mem (hU.mem_nhds hp) fun x hx ↦ hf_cr.2 x hx
  rw [CRHeisenberg.crZ1_def, hzb.crZ_eq 0, CRHeisenberg.crZ_const, zero_sub] at hcomm
  linear_combination -hcomm

/-- For a `C^3` CR function `f` on an open set `U`, `Z̄²(Z f) = 0` on `U`. -/
theorem crZBar1_crZBar1_crZ1_of_isAnalyticCRFunctionOn {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f : CRHeisenberg 1 → ℂ} (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U f)
    (hf3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 3 f U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    CRHeisenberg.crZBar1 (CRHeisenberg.crZBar1 (CRHeisenberg.crZ1 f)) p = 0 := by
  have hf2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 f U := hf3.of_le (by norm_num)
  have hev : CRHeisenberg.crZBar1 (CRHeisenberg.crZ1 f) =ᶠ[𝓝 p]
      fun x ↦ (2 * Complex.I) * CRHeisenberg.vertTC f x :=
    eventually_of_mem (hU.mem_nhds hp) fun _ hx ↦ crZBar1_crZ1_of_isAnalyticCRFunctionOn hU hf_cr
      hf2 hx
  have hzb : CRHeisenberg.crZBar1 f =ᶠ[𝓝 p] fun _ ↦ 0 :=
    eventually_of_mem (hU.mem_nhds hp) fun x hx ↦ hf_cr.2 x hx
  rw [CRHeisenberg.crZBar1_def, hev.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1,
    CRHeisenberg.crZBar1_const_mul, ← CRHeisenberg.vertTC_crZBar1 (hf2.contMDiffAt
      (hU.mem_nhds hp)), hzb.vertTC_eq, CRHeisenberg.vertTC_const, mul_zero]

/-- For a `C^3` CR function `f` on an open set `U`, `Z(Z̄(Z f)) = 2 i T(Z f)` on `U`. -/
theorem crZ1_crZBar1_crZ1_of_isAnalyticCRFunctionOn {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f : CRHeisenberg 1 → ℂ} (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U f)
    (hf3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 3 f U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 (CRHeisenberg.crZ1 f)) p =
      2 * Complex.I * CRHeisenberg.vertTC (CRHeisenberg.crZ1 f) p := by
  have hf2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 f U := hf3.of_le (by norm_num)
  have hev : CRHeisenberg.crZBar1 (CRHeisenberg.crZ1 f) =ᶠ[𝓝 p]
      fun x ↦ (2 * Complex.I) * CRHeisenberg.vertTC f x :=
    eventually_of_mem (hU.mem_nhds hp) fun _ hx ↦ crZBar1_crZ1_of_isAnalyticCRFunctionOn hU hf_cr
      hf2 hx
  rw [CRHeisenberg.crZ1_def, hev.crZ_eq 0, CRHeisenberg.crZ_eq_crZ1, CRHeisenberg.crZ1_const_mul,
    ← CRHeisenberg.vertTC_crZ1 (hf2.contMDiffAt (hU.mem_nhds hp))]

/-- Every `(Z f)²` of a `C^3` CR function `f` on an open set `U` lies in `ker D'_{2,H}`. -/
theorem heisenbergD2Prime_sq_crZ1_eq_zero {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f : CRHeisenberg 1 → ℂ} (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U f)
    (hf3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 3 f U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    heisenbergD2Prime (fun x ↦ (CRHeisenberg.crZ1 f x) ^ 2) p = 0 := by
  rw [heisenbergD2Prime_sq hU (contMDiffOn_crZ1 hU (by norm_num) hf3) hp,
    crZ1_crZBar1_crZ1_of_isAnalyticCRFunctionOn hU hf_cr hf3 hp, sub_self, mul_zero]

/-- Every `(Z f)²` of a `C^3` CR function `f` on an open set `U` lies in `ker D''_{2,H}`. -/
theorem heisenbergD2DoublePrime_sq_crZ1_eq_zero {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {f : CRHeisenberg 1 → ℂ} (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U f)
    (hf3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 3 f U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    heisenbergD2DoublePrime (fun x ↦ (CRHeisenberg.crZ1 f x) ^ 2) p = 0 := by
  rw [heisenbergD2DoublePrime_sq hU (contMDiffOn_crZ1 hU (by norm_num) hf3) hp,
    crZBar1_crZBar1_crZ1_of_isAnalyticCRFunctionOn hU hf_cr hf3 hp, mul_zero]

/-- For an analytic CR map `g` on an open set `U`, `Z̄ g₂ = -i g₁ Z g₁̄` on `U`. -/
theorem crZBar1_vert_comp_of_isAnalyticCRMapOn {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    {p : CRHeisenberg 1} (hp : p ∈ U) : CRHeisenberg.crZBar1 (fun x ↦ ((g x).vert : ℂ)) p =
      -Complex.I * (g p).zCoord * star (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p) := by
  have hg1 := (hg_cr.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero
  have hu := (CRHeisenberg.crZBar1_complexPotential_comp hg1).symm.trans (hg_cr.2.2 p hp)
  rw [hg_cr.2.1 p hp, mul_zero, add_zero,
    show CRHeisenberg.crZBar1 ((starRingEnd ℂ) ∘ CRHeisenberg.zCoord ∘ g) p =
      star (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p) from
      (CRHeisenberg.star_crZ1 (CRHeisenberg.zCoord ∘ g) p).symm] at hu
  change CRHeisenberg.crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p = _; linear_combination hu

/-- For an analytic CR map `g` on an open set `U`, `Z g₂ = i ḡ₁ Z g₁` on `U`. -/
theorem crZ1_vert_comp_of_isAnalyticCRMapOn {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    {p : CRHeisenberg 1} (hp : p ∈ U) : CRHeisenberg.crZ1 (fun x ↦ ((g x).vert : ℂ)) p =
      Complex.I * star (g p).zCoord * CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p := by
  have hs := congrArg star (crZBar1_vert_comp_of_isAnalyticCRMapOn hU hg_cr hp)
  rw [show star (CRHeisenberg.crZBar1 (fun x ↦ ((g x).vert : ℂ)) p) =
      CRHeisenberg.crZ1 (fun x ↦ ((g x).vert : ℂ)) p by
    rw [CRHeisenberg.star_crZBar1]; congr 1; ext x; simp] at hs
  simpa only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_conj,
    neg_neg, mul_comm, mul_left_comm, mul_assoc] using hs

/-- For a `C^2` analytic CR map `g` on `U` with `ψ = crZ1 (zCoord ∘ g)`,
`T g₂ = ‖ψ‖² + (g₁ Z ψ̄ + ḡ₁ Z̄ ψ) / 2` on `U`. -/
theorem vertTC_vert_comp_of_isAnalyticCRMapOn {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 2 g U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    CRHeisenberg.vertTC (fun x ↦ ((g x).vert : ℂ)) p = (‖ψ p‖ ^ 2 : ℂ) +
      2⁻¹ * ((g p).zCoord * CRHeisenberg.crZ1 (fun x ↦ star (ψ x)) p +
        star (g p).zCoord * CRHeisenberg.crZBar1 ψ p) := by
  intro ψ; have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hg_v2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 (fun x ↦ ((g x).vert : ℂ)) U :=
    (Complex.ofRealCLM.contDiff.of_le le_top).contMDiff.comp_contMDiffOn
      (CRHeisenberg.contMDiff_vert_one.comp_contMDiffOn hg2)
  have hg_z2 := CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg2
  have hdz := mdiff_of_contMDiffOn_succ hU h12 hg_z2 hp
  have hdψ := ((contMDiffOn_crZ1 hU h12 hg_z2).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt
    one_ne_zero
  have hzb_ev : CRHeisenberg.crZBar1 (fun x ↦ ((g x).vert : ℂ)) =ᶠ[𝓝 p]
      fun x ↦ (-Complex.I) * ((CRHeisenberg.zCoord ∘ g) x * star (ψ x)) :=
    eventually_of_mem (hU.mem_nhds hp) fun x hx ↦ by
      rw [crZBar1_vert_comp_of_isAnalyticCRMapOn hU hg_cr hx]; dsimp [ψ]; ring
  have hz_ev : CRHeisenberg.crZ1 (fun x ↦ ((g x).vert : ℂ)) =ᶠ[𝓝 p]
      fun x ↦ Complex.I * (star ((CRHeisenberg.zCoord ∘ g) x) * ψ x) :=
    eventually_of_mem (hU.mem_nhds hp) fun x hx ↦ by
      rw [crZ1_vert_comp_of_isAnalyticCRMapOn hU hg_cr hx]; dsimp [ψ]; ring
  have hcomm := CRHeisenberg.crZ1_crZBar1_sub_crZBar1_crZ1 (hg_v2.contMDiffAt (hU.mem_nhds hp))
  rw [CRHeisenberg.crZ1_def, hzb_ev.crZ_eq 0, CRHeisenberg.crZ_eq_crZ1, CRHeisenberg.crZBar1_def,
    hz_ev.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1, CRHeisenberg.crZ1_const_mul,
    CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZ1_mul hdz (mdiff_star hdψ),
    CRHeisenberg.crZBar1_mul (mdiff_star hdz) hdψ,
    show CRHeisenberg.crZBar1 (fun x ↦ star ((CRHeisenberg.zCoord ∘ g) x)) p = star (ψ p) from
      (CRHeisenberg.star_crZ1 (CRHeisenberg.zCoord ∘ g) p).symm] at hcomm
  dsimp only [Function.comp_apply, ψ] at hcomm
  have hlin : -2 * Complex.I * (CRHeisenberg.vertTC (fun x ↦ ((g x).vert : ℂ)) p -
      ((‖ψ p‖ ^ 2 : ℂ) + 2⁻¹ * ((g p).zCoord * CRHeisenberg.crZ1 (fun x ↦ star (ψ x)) p +
        star (g p).zCoord * CRHeisenberg.crZBar1 ψ p))) = 0 := by
    rw [ofReal_norm_sq]; dsimp only [ψ]; linear_combination -hcomm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) I_ne_zero))

/-- For any `C^3` CR function `f` on `U` with `ψ = crZ1 f`, the CR-partner coframe defect
`Z̄(ψ ψ̄ + (f Z ψ̄ + f̄ Z̄ ψ)/2) - T(-i f ψ̄)` equals `2 ψ̄ Z̄ ψ + ψ Z̄ ψ̄`. -/
theorem crZBar1_sub_vertTC_crPartner_of_isAnalyticCRFunctionOn {U : Set (CRHeisenberg 1)}
    (hU : IsOpen U) {f : CRHeisenberg 1 → ℂ} (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U f)
    (hf3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 3 f U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 f
    CRHeisenberg.crZBar1 (fun x ↦ ψ x * star (ψ x) +
        2⁻¹ * (f x * CRHeisenberg.crZ1 (fun y ↦ star (ψ y)) x +
          star (f x) * CRHeisenberg.crZBar1 ψ x)) p -
      CRHeisenberg.vertTC (fun x ↦ (-Complex.I) * (f x * star (ψ x))) p =
      2 * star (ψ p) * CRHeisenberg.crZBar1 ψ p +
        ψ p * CRHeisenberg.crZBar1 (fun x ↦ star (ψ x)) p := by
  intro ψ; have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have h23 : (2 : ℕ∞ω) + 1 ≤ 3 := by norm_num
  have hψ2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 ψ U := contMDiffOn_crZ1 hU h23 hf3
  have hdf := mdiff_of_contMDiffOn_succ hU h23 hf3 hp
  have hdψ := mdiff_of_contMDiffOn_succ hU h12 hψ2 hp
  have hdzbψ := ((contMDiffOn_crZBar1 hU h12 hψ2).contMDiffAt
    (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero
  have hdzsψ := ((contMDiffOn_crZ1 hU h12 (contMDiffOn_star hψ2)).contMDiffAt
    (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero
  have hTf := crZBar1_crZ1_of_isAnalyticCRFunctionOn hU hf_cr (hf3.of_le (by norm_num)) hp
  have hTsψ : CRHeisenberg.crZBar1 (CRHeisenberg.crZ1 (fun y ↦ star (ψ y))) p =
      -2 * Complex.I * CRHeisenberg.vertTC (fun y ↦ star (ψ y)) p := by
    have hs := congrArg star (crZ1_crZBar1_crZ1_of_isAnalyticCRFunctionOn hU hf_cr hf3 hp)
    have hs1 : star (CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 ψ) p) =
        CRHeisenberg.crZBar1 (CRHeisenberg.crZ1 (fun y ↦ star (ψ y))) p := by
      rw [CRHeisenberg.star_crZ1]; congr 1; ext x; exact CRHeisenberg.star_crZBar1 ψ x
    dsimp only [ψ] at hs1 ⊢
    rw [hs1, star_mul', star_mul', CRHeisenberg.star_vertTC, star_ofNat, Complex.star_def,
      Complex.conj_I] at hs
    simp only [Complex.star_def]; linear_combination hs
  rw [CRHeisenberg.crZBar1_add (mdiff_mul hdψ (mdiff_star hdψ))
      (mdiff_const_mul 2⁻¹ (mdiff_add (mdiff_mul hdf hdzsψ) (mdiff_mul (mdiff_star hdf) hdzbψ))),
    CRHeisenberg.crZBar1_mul hdψ (mdiff_star hdψ), CRHeisenberg.crZBar1_const_mul,
    CRHeisenberg.crZBar1_add (mdiff_mul hdf hdzsψ) (mdiff_mul (mdiff_star hdf) hdzbψ),
    CRHeisenberg.crZBar1_mul hdf hdzsψ, CRHeisenberg.crZBar1_mul (mdiff_star hdf) hdzbψ,
    hf_cr.2 p hp, crZBar1_crZBar1_crZ1_of_isAnalyticCRFunctionOn hU hf_cr hf3 hp,
    show CRHeisenberg.crZBar1 (fun x ↦ star (f x)) p = star (ψ p) from
      (CRHeisenberg.star_crZ1 f p).symm,
    CRHeisenberg.vertTC_const_mul, CRHeisenberg.vertTC_mul hdf (mdiff_star hdψ)]
  dsimp only [ψ] at *
  linear_combination 2⁻¹ * f p * hTsψ - 2⁻¹ * star (CRHeisenberg.crZ1 f p) * hTf

/-- Division-free CR compatibility `2 ψ̄ Z̄ ψ + ψ Z̄ ψ̄ = 0` for `ψ = crZ1 (zCoord ∘ g)` when `g` is
a `C^2` analytic CR map on `U` whose horizontal coordinate `zCoord ∘ g` is `C^3` on `U`. -/
theorem two_mul_star_mul_crZBar1_add_eq_zero_of_zCoord_contMDiffOn_three
    {U : Set (CRHeisenberg 1)} (hU : IsOpen U) {g : CRHeisenberg 1 → CRHeisenberg 1}
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 2 g U)
    (hz3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 3 (CRHeisenberg.zCoord ∘ g) U)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    2 * star (ψ p) * CRHeisenberg.crZBar1 ψ p +
      ψ p * CRHeisenberg.crZBar1 (fun x ↦ star (ψ x)) p = 0 := by
  intro ψ
  have hg_v2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 (fun x ↦ ((g x).vert : ℂ)) U :=
    (Complex.ofRealCLM.contDiff.of_le le_top).contMDiff.comp_contMDiffOn
      (CRHeisenberg.contMDiff_vert_one.comp_contMDiffOn hg2)
  have hzb_ev : CRHeisenberg.crZBar1 (fun x ↦ ((g x).vert : ℂ)) =ᶠ[𝓝 p]
      fun x ↦ (-Complex.I) * ((CRHeisenberg.zCoord ∘ g) x * star (ψ x)) :=
    eventually_of_mem (hU.mem_nhds hp) fun x hx ↦ by
      rw [crZBar1_vert_comp_of_isAnalyticCRMapOn hU hg_cr hx]; dsimp [ψ]; ring
  have hT_ev : CRHeisenberg.vertTC (fun x ↦ ((g x).vert : ℂ)) =ᶠ[𝓝 p]
      fun x ↦ ψ x * star (ψ x) +
        2⁻¹ * ((CRHeisenberg.zCoord ∘ g) x * CRHeisenberg.crZ1 (fun y ↦ star (ψ y)) x +
          star ((CRHeisenberg.zCoord ∘ g) x) * CRHeisenberg.crZBar1 ψ x) :=
    eventually_of_mem (hU.mem_nhds hp) fun x hx ↦ by
      rw [vertTC_vert_comp_of_isAnalyticCRMapOn hU hg_cr hg2 hx, ofReal_norm_sq]; rfl
  have hdef := crZBar1_sub_vertTC_crPartner_of_isAnalyticCRFunctionOn hU
    ⟨CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg_cr.1, hg_cr.2.1⟩ hz3 hp
  dsimp only at hdef
  rw [← hdef, CRHeisenberg.crZBar1_def, ← hT_ev.crZBar_eq 0, ← CRHeisenberg.crZBar1_def,
    ← hzb_ev.vertTC_eq, CRHeisenberg.vertTC_crZBar1 (hg_v2.contMDiffAt (hU.mem_nhds hp)), sub_self]

/-- Division-free CR compatibility `2 ψ̄ Z̄ ψ + ψ Z̄ ψ̄ = 0` for `ψ = crZ1 (zCoord ∘ g)` of a `C^3`
analytic CR map `g` on an open set `U`. -/
theorem two_mul_star_mul_crZBar1_add_eq_zero {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 3 g U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    2 * star (ψ p) * CRHeisenberg.crZBar1 ψ p +
      ψ p * CRHeisenberg.crZBar1 (fun x ↦ star (ψ x)) p = 0 :=
  two_mul_star_mul_crZBar1_add_eq_zero_of_zCoord_contMDiffOn_three hU hg_cr
    (hg3.of_le (by norm_num)) (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg3) hp

/-- For a `C^3` analytic CR map `g` on an open set `U`, `(Z g₁)²` lies in `ker B_{2,H}` on `U`. -/
theorem heisenbergB2_sq_crZ1_zCoord_eq_zero {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 3 g U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    heisenbergB2 (fun x ↦ (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) x) ^ 2) p = 0 := by
  have hψ := mdiff_of_contMDiffOn_succ hU (m := 1) (k := 2) (by norm_num)
    (contMDiffOn_crZ1 hU (by norm_num) (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg3)) hp
  rw [heisenbergB2_sq hψ, two_mul_star_mul_crZBar1_add_eq_zero hU hg_cr hg3 hp, mul_zero]

/-! ### Exact CR Pullback Covariance Laws -/

/-- **CR pullback covariance of `heisenbergB2`**: for a `C^3` analytic CR map `g : U → V` and `C^2`
`q` on `V`, `B_{2,H}(g^* q)(p) = ‖ψ(p)‖^4 · star(ψ(p)) · B_{2,H}(q)(g(p))` (`ψ = Z g₁`). -/
theorem heisenbergB2_pullback {U V : Set (CRHeisenberg 1)} (hU : IsOpen U) (hV : IsOpen V)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hmaps : MapsTo g U V)
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 3 g U)
    {q : CRHeisenberg 1 → ℂ} (hq2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 q V)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    heisenbergB2 (heisenbergQDPullback g q) p =
      (‖ψ p‖ ^ 4 : ℂ) * star (ψ p) * heisenbergB2 q (g p) := by
  intro ψ; have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hq_gp := mdiff_of_contMDiffOn_succ hV h12 hq2 (hmaps hp)
  have hQ_p := hq_gp.comp p ((hg_cr.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero)
  have hψ_p := mdiff_of_contMDiffOn_succ hU h12
    (contMDiffOn_crZ1 hU (by norm_num) (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg3)) hp
  have hB2_Q : heisenbergB2 (q ∘ g) p = star (ψ p) * heisenbergB2 q (g p) := by
    rw [heisenbergB2_eq_of_mdifferentiableAt hQ_p, heisenbergB2_eq_of_mdifferentiableAt hq_gp,
      show ((starRingEnd ℂ) ∘ (q ∘ g)) = ((starRingEnd ℂ) ∘ q) ∘ g from rfl,
      hg_cr.crZBar1_comp hU hp (mdiff_conj hq_gp), hg_cr.crZBar1_comp hU hp hq_gp]
    dsimp [ψ]; ring
  rw [show heisenbergQDPullback g q = fun x ↦ (q ∘ g) x * ψ x ^ 2 from rfl,
    heisenbergB2_mul hQ_p (mdiff_sq hψ_p), heisenbergB2_sq_crZ1_zCoord_eq_zero hU hg_cr hg3 hp,
    hB2_Q, norm_pow]
  dsimp [ψ]; push_cast; ring

private lemma pullback_jet_setup {U V : Set (CRHeisenberg 1)} (hU : IsOpen U) (hV : IsOpen V)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hmaps : MapsTo g U V)
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 3 g U)
    {q : CRHeisenberg 1 → ℂ} (hq2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 q V)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 (q ∘ g) U ∧
      ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 (fun x ↦ ψ x ^ 2) U ∧
      (CRHeisenberg.crZBar1 (q ∘ g) =ᶠ[𝓝 p]
        fun x ↦ star (ψ x) * ((CRHeisenberg.crZBar1 q ∘ g) x)) ∧
      MDiffC ψ p ∧ MDiffC (CRHeisenberg.crZBar1 q) (g p) ∧
      MDiffC (CRHeisenberg.crZBar1 q ∘ g) p ∧ MDiffC q (g p) := by
  intro ψ; have h12 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hψ2 := contMDiffOn_crZ1 hU (m := 2) (by norm_num)
    (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg3)
  have hd_zbq := ((contMDiffOn_crZBar1 hV h12 hq2).contMDiffAt
    (hV.mem_nhds (hmaps hp))).mdifferentiableAt one_ne_zero
  exact ⟨hq2.comp (hg3.of_le (by norm_num)) hmaps,
    by simpa only [sq] using contMDiffOn_cmul hψ2 hψ2,
    eventually_of_mem (hU.mem_nhds hp) fun x hx ↦
      hg_cr.crZBar1_comp hU hx (mdiff_of_contMDiffOn_succ hV h12 hq2 (hmaps hx)),
    mdiff_of_contMDiffOn_succ hU h12 hψ2 hp, hd_zbq,
    hd_zbq.comp p ((hg_cr.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero),
    mdiff_of_contMDiffOn_succ hV h12 hq2 (hmaps hp)⟩

/-- **CR pullback covariance of `heisenbergD2DoublePrime`**:
`D''_{2,H}(g^* q)(p) = ψ(p)^4 · star(ψ(p))^2 · D''_{2,H}(q)(g(p))` where `ψ = crZ1 (zCoord ∘ g)`. -/
theorem heisenbergD2DoublePrime_pullback {U V : Set (CRHeisenberg 1)} (hU : IsOpen U)
    (hV : IsOpen V) {g : CRHeisenberg 1 → CRHeisenberg 1} (hmaps : MapsTo g U V)
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 3 g U)
    {q : CRHeisenberg 1 → ℂ} (hq2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 q V)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    heisenbergD2DoublePrime (heisenbergQDPullback g q) p =
      (ψ p) ^ 4 * star (ψ p) ^ 2 * heisenbergD2DoublePrime q (g p) := by
  intro ψ; obtain ⟨hQ2, hs2, hzbQ_ev, hd_ψ, hd_zbq, hd_zbq_comp, _⟩ :=
    pullback_jet_setup hU hV hmaps hg_cr hg3 hq2 hp
  have hD2_Q : heisenbergD2DoublePrime (q ∘ g) p =
      star (ψ p) ^ 2 * heisenbergD2DoublePrime q (g p) +
        2 * q (g p) * CRHeisenberg.crZBar1 q (g p) *
          CRHeisenberg.crZBar1 (fun x ↦ star (ψ x)) p := by
    rw [heisenbergD2DoublePrime_apply, heisenbergD2DoublePrime_apply, CRHeisenberg.crZBar1_def,
      hzbQ_ev.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1, hzbQ_ev.self_of_nhds,
      CRHeisenberg.crZBar1_mul (mdiff_star hd_ψ) hd_zbq_comp, hg_cr.crZBar1_comp hU hp hd_zbq]
    dsimp [ψ]; ring
  have hcompat := two_mul_star_mul_crZBar1_add_eq_zero hU hg_cr hg3 hp
  rw [show heisenbergQDPullback g q = fun x ↦ (q ∘ g) x * ψ x ^ 2 from rfl,
    heisenbergD2DoublePrime_mul hU hQ2 hs2 hp,
    heisenbergD2DoublePrime_sq_crZ1_eq_zero hU
      ⟨CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg_cr.1, hg_cr.2.1⟩
      (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg3) hp,
    hD2_Q, hzbQ_ev.self_of_nhds, crZBar1_sq hd_ψ]
  dsimp only [Function.comp_apply, ψ] at *
  linear_combination 2 * q (g p) * (ψ p) ^ 3 * CRHeisenberg.crZBar1 q (g p) * hcompat

/-- **CR pullback covariance of `heisenbergD2Prime`**:
`D'_{2,H}(g^* q)(p) = ψ(p)^5 · star(ψ(p)) · D'_{2,H}(q)(g(p))` where `ψ = crZ1 (zCoord ∘ g)`. -/
theorem heisenbergD2Prime_pullback {U V : Set (CRHeisenberg 1)} (hU : IsOpen U)
    (hV : IsOpen V) {g : CRHeisenberg 1 → CRHeisenberg 1} (hmaps : MapsTo g U V)
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg3 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, Euclid3) 3 g U)
    {q : CRHeisenberg 1 → ℂ} (hq2 : ContMDiffOn 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2 q V)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    heisenbergD2Prime (heisenbergQDPullback g q) p =
      (ψ p) ^ 5 * star (ψ p) * heisenbergD2Prime q (g p) := by
  intro ψ; obtain ⟨hQ2, hs2, hzbQ_ev, hd_ψ, hd_zbq, hd_zbq_comp, hq_gp⟩ :=
    pullback_jet_setup hU hV hmaps hg_cr hg3 hq2 hp
  have hTQ := hg_cr.vertTC_comp hU hp
    ((hg3.of_le (by norm_num)).contMDiffAt (hU.mem_nhds hp)) hq_gp
  rw [Complex.ofReal_pow, ofReal_norm_sq,
    show ((starRingEnd ℂ) ∘ CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)) =
      fun x ↦ (starRingEnd ℂ) (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) x) from rfl] at hTQ
  have hD1_Q : heisenbergD2Prime (q ∘ g) p = ψ p * star (ψ p) * heisenbergD2Prime q (g p) +
      4 * q (g p) * CRHeisenberg.crZ1 (fun x ↦ star (ψ x)) p * CRHeisenberg.crZBar1 q (g p) -
      2 * q (g p) * CRHeisenberg.crZBar1 ψ p * CRHeisenberg.crZ1 q (g p) := by
    rw [heisenbergD2Prime_apply, heisenbergD2Prime_apply, CRHeisenberg.crZ1_def,
      hzbQ_ev.crZ_eq 0, CRHeisenberg.crZ_eq_crZ1, hzbQ_ev.self_of_nhds,
      hg_cr.crZ1_comp hU hp hq_gp, CRHeisenberg.crZ1_mul (mdiff_star hd_ψ) hd_zbq_comp,
      hg_cr.crZ1_comp hU hp hd_zbq]
    change _ = ψ p * (starRingEnd ℂ) (ψ p) * _ +
      4 * q (g p) * CRHeisenberg.crZ1 (fun x ↦ (starRingEnd ℂ) (ψ x)) p *
        CRHeisenberg.crZBar1 q (g p) - _
    dsimp only [Function.comp_apply, Complex.star_def, ψ] at hTQ ⊢
    linear_combination 2 * q (g p) * hTQ
  have hcompat_star : 2 * ψ p * CRHeisenberg.crZ1 (fun x ↦ star (ψ x)) p +
      star (ψ p) * CRHeisenberg.crZ1 ψ p = 0 := by
    have hs := congrArg star (two_mul_star_mul_crZBar1_add_eq_zero hU hg_cr hg3 hp)
    have hs1 := CRHeisenberg.star_crZBar1 ψ p
    have hs2 : star (CRHeisenberg.crZBar1 (fun x ↦ star (ψ x)) p) = CRHeisenberg.crZ1 ψ p := by
      rw [CRHeisenberg.star_crZBar1]; congr 1; ext x; exact star_star (ψ x)
    dsimp only [ψ] at hs hs1 hs2 ⊢
    simp only [star_add, star_mul', star_ofNat, star_star, star_zero, hs1, hs2] at hs
    linear_combination hs
  rw [show heisenbergQDPullback g q = fun x ↦ (q ∘ g) x * ψ x ^ 2 from rfl,
    heisenbergD2Prime_mul hU hQ2 hs2 hp,
    heisenbergD2Prime_sq_crZ1_eq_zero hU
      ⟨CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg_cr.1, hg_cr.2.1⟩
      (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg3) hp,
    hD1_Q, hg_cr.crZ1_comp hU hp hq_gp, hzbQ_ev.self_of_nhds, crZ1_sq hd_ψ, crZBar1_sq hd_ψ]
  dsimp only [Function.comp_apply, ψ] at *
  linear_combination 2 * q (g p) * (ψ p) ^ 3 * CRHeisenberg.crZBar1 q (g p) * hcompat_star

/-! ### Concrete Benchmark Quadratic Differentials (Examples 1 and 3) -/

/-- **Example 1** (`[z̄² / (t + i |z|²)² dz²]_ω`): a Heisenberg quadratic differential on `{1}ᶜ`
lying in `ker D'_{2,H} ∩ ker D''_{2,H}` but not in `ker B_{2,H}`. -/
def example1QD (p : CRHeisenberg 1) : ℂ := star p.zCoord ^ 2 / p.complexPotential ^ 2
/-- Definitional unfolding of `example1QD`. -/
theorem example1QD_def (p : CRHeisenberg 1) :
    example1QD p = star p.zCoord ^ 2 / p.complexPotential ^ 2 := rfl
@[simp] theorem example1QD_apply (p : CRHeisenberg 1) :
    example1QD p = star p.zCoord ^ 2 / p.complexPotential ^ 2 := rfl

private lemma example1QD_crZBar1 {p : CRHeisenberg 1} (hp : p ≠ 1) :
    CRHeisenberg.crZBar1 example1QD p = 2 * star p.zCoord / p.complexPotential ^ 2 := by
  have hu : p.complexPotential ≠ 0 := mt CRHeisenberg.complexPotential_eq_zero_iff.mp hp
  have hdsz := mdiff_star ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p)
  have hdu := (CRHeisenberg.contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
  rw [funext example1QD_def, CRHeisenberg.crZBar1_div (mdiff_sq hdsz) (mdiff_sq hdu)
      (pow_ne_zero 2 hu), crZBar1_sq hdsz, crZBar1_sq hdu, CRHeisenberg.crZBar1_star_zCoord,
    CRHeisenberg.crZBar1_complexPotential]
  field_simp [hu]; ring

/-- Away from `1`, `example1QD` lies in the kernel of `heisenbergD2DoublePrime`. -/
theorem heisenbergD2DoublePrime_example1QD {p : CRHeisenberg 1} (hp : p ≠ 1) :
    heisenbergD2DoublePrime example1QD p = 0 := by
  have hu : p.complexPotential ≠ 0 := mt CRHeisenberg.complexPotential_eq_zero_iff.mp hp
  have hzb_ev : CRHeisenberg.crZBar1 example1QD =ᶠ[𝓝 p]
      fun x ↦ 2 * star x.zCoord / x.complexPotential ^ 2 :=
    eventually_of_mem (isOpen_compl_singleton.mem_nhds hp) fun _ hx ↦ example1QD_crZBar1 hx
  have hdsz := mdiff_star ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p)
  have hdu := (CRHeisenberg.contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
  rw [heisenbergD2DoublePrime_apply, example1QD_apply, example1QD_crZBar1 hp,
    CRHeisenberg.crZBar1_def, hzb_ev.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1,
    CRHeisenberg.crZBar1_div (mdiff_const_mul 2 hdsz) (mdiff_sq hdu) (pow_ne_zero 2 hu),
    CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZBar1_star_zCoord, crZBar1_sq hdu,
    CRHeisenberg.crZBar1_complexPotential]
  field_simp [hu]; ring

/-- Away from `1`, `example1QD` lies in the kernel of `heisenbergD2Prime`. -/
theorem heisenbergD2Prime_example1QD {p : CRHeisenberg 1} (hp : p ≠ 1) :
    heisenbergD2Prime example1QD p = 0 := by
  have hu : p.complexPotential ≠ 0 := mt CRHeisenberg.complexPotential_eq_zero_iff.mp hp
  have hu2 : p.complexPotential ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hzb_ev : CRHeisenberg.crZBar1 example1QD =ᶠ[𝓝 p]
      fun x ↦ 2 * star x.zCoord / x.complexPotential ^ 2 :=
    eventually_of_mem (isOpen_compl_singleton.mem_nhds hp) fun _ hx ↦ example1QD_crZBar1 hx
  have hdsz := mdiff_star ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p)
  have hdu := (CRHeisenberg.contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
  rw [heisenbergD2Prime_apply, example1QD_apply, example1QD_crZBar1 hp, CRHeisenberg.crZ1_def,
    hzb_ev.crZ_eq 0, CRHeisenberg.crZ_eq_crZ1,
    CRHeisenberg.crZ1_div (mdiff_const_mul 2 hdsz) (mdiff_sq hdu) hu2,
    CRHeisenberg.crZ1_const_mul, CRHeisenberg.crZ1_star_zCoord, funext example1QD_def,
    CRHeisenberg.crZ1_div (mdiff_sq hdsz) (mdiff_sq hdu) hu2, crZ1_sq hdsz, crZ1_sq hdu,
    CRHeisenberg.crZ1_star_zCoord, CRHeisenberg.crZ1_complexPotential,
    CRHeisenberg.vertTC_div (mdiff_sq hdsz) (mdiff_sq hdu) hu2, vertTC_sq hdsz, vertTC_sq hdu,
    CRHeisenberg.vertTC_star_zCoord, CRHeisenberg.vertTC_complexPotential]
  field_simp [hu]; ring

/-- Explicit evaluation showing `heisenbergB2 example1QD (CRHeisenberg.mk1 1 1) ≠ 0`. -/
theorem heisenbergB2_example1QD_mk1_one_one_ne_zero :
    heisenbergB2 example1QD (CRHeisenberg.mk1 1 1) ≠ 0 := by
  set p₀ := CRHeisenberg.mk1 1 1
  have hp₀ : p₀ ≠ 1 := fun h ↦ by have hv := congrArg CRHeisenberg.vert h; simp [p₀] at hv
  have hu : p₀.complexPotential ≠ 0 := mt CRHeisenberg.complexPotential_eq_zero_iff.mp hp₀
  have hdz := (CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p₀
  have hdu := (CRHeisenberg.contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p₀
  have hq1_md : MDiffC example1QD p₀ := (funext example1QD_def) ▸
    mdiff_div (mdiff_sq (mdiff_star hdz)) (mdiff_sq hdu) (pow_ne_zero 2 hu)
  have hconj_q1 : ((starRingEnd ℂ) ∘ example1QD) =
      fun x : CRHeisenberg 1 ↦ x.zCoord ^ 2 / star x.complexPotential ^ 2 := by ext x; simp
  rw [heisenbergB2_eq_of_mdifferentiableAt hq1_md, example1QD_crZBar1 hp₀, hconj_q1,
    CRHeisenberg.crZBar1_div (mdiff_sq hdz) (mdiff_sq (mdiff_star hdu))
      (pow_ne_zero 2 (star_ne_zero.mpr hu)),
    crZBar1_sq hdz, crZBar1_sq (mdiff_star hdu), CRHeisenberg.crZBar1_zCoord,
    CRHeisenberg.crZBar1_star_complexPotential, example1QD_apply]
  have hs1pI : star ((1 : ℂ) + Complex.I) = 1 - Complex.I := by apply Complex.ext <;> simp
  simp only [show p₀.zCoord = 1 by simp [p₀], show p₀.complexPotential = 1 + Complex.I by simp [p₀],
    star_div₀, star_pow, star_one, hs1pI]
  intro hzero
  have h1pI : (1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have h1mI : (1 : ℂ) - Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  field_simp [h1pI, h1mI] at hzero; ring_nf at hzero
  have hre := congrArg Complex.re hzero; norm_num at hre

/-- **Example 3** (`[(t - i |z|²)² / (t + i |z|²)⁴ dz²]_ω`): pullback of `[dz²]_ω` along
`CRHeisenberg.koranyiInversion`, annihilated by `D'_{2,H}`, `D''_{2,H}`, and `B_{2,H}` on `{1}ᶜ`. -/
def example3QD (p : CRHeisenberg 1) : ℂ := star p.complexPotential ^ 2 / p.complexPotential ^ 4
/-- Definitional unfolding of `example3QD`. -/
theorem example3QD_def (p : CRHeisenberg 1) :
    example3QD p = star p.complexPotential ^ 2 / p.complexPotential ^ 4 := rfl
@[simp] theorem example3QD_apply (p : CRHeisenberg 1) :
    example3QD p = star p.complexPotential ^ 2 / p.complexPotential ^ 4 := rfl
/-- On `{1}ᶜ`, `example3QD` is `heisenbergQDPullback CRHeisenberg.koranyiInversion (fun _ ↦ 1)`. -/
theorem example3QD_eq_heisenbergQDPullback_koranyiInversion {p : CRHeisenberg 1} (hp : p ≠ 1) :
    example3QD p = heisenbergQDPullback CRHeisenberg.koranyiInversion (fun _ ↦ 1) p := by
  rw [heisenbergQDPullback_apply, CRHeisenberg.crZ1_zCoord_koranyiInversion hp, example3QD_apply]
  ring

private lemma example3QD_eventuallyEq {p : CRHeisenberg 1} (hp : p ≠ 1) :
    example3QD =ᶠ[𝓝 p] heisenbergQDPullback CRHeisenberg.koranyiInversion (fun _ ↦ 1) :=
  eventually_of_mem (isOpen_compl_singleton.mem_nhds hp) fun _ hx ↦
    example3QD_eq_heisenbergQDPullback_koranyiInversion hx

/-- Away from `1`, `example3QD` lies in `ker heisenbergD2Prime`. -/
theorem heisenbergD2Prime_example3QD {p : CRHeisenberg 1} (hp : p ≠ 1) :
    heisenbergD2Prime example3QD p = 0 := by
  rw [heisenbergD2Prime_congr_nhds (example3QD_eventuallyEq hp),
    heisenbergD2Prime_pullback isOpen_compl_singleton isOpen_univ (mapsTo_univ _ _)
      CRHeisenberg.isAnalyticCRMapOn_koranyiInversion CRHeisenberg.contMDiffOn_koranyiInversion
      contMDiffOn_const hp, heisenbergD2Prime_const, Pi.zero_apply, mul_zero]

/-- Away from `1`, `example3QD` lies in `ker heisenbergD2DoublePrime`. -/
theorem heisenbergD2DoublePrime_example3QD {p : CRHeisenberg 1} (hp : p ≠ 1) :
    heisenbergD2DoublePrime example3QD p = 0 := by
  rw [heisenbergD2DoublePrime_congr_nhds (example3QD_eventuallyEq hp),
    heisenbergD2DoublePrime_pullback isOpen_compl_singleton isOpen_univ (mapsTo_univ _ _)
      CRHeisenberg.isAnalyticCRMapOn_koranyiInversion CRHeisenberg.contMDiffOn_koranyiInversion
      contMDiffOn_const hp, heisenbergD2DoublePrime_const, Pi.zero_apply, mul_zero]

/-- Away from `1`, `example3QD` lies in `ker heisenbergB2`. -/
theorem heisenbergB2_example3QD {p : CRHeisenberg 1} (hp : p ≠ 1) :
    heisenbergB2 example3QD p = 0 := by
  rw [heisenbergB2_congr_nhds (example3QD_eventuallyEq hp),
    heisenbergB2_pullback isOpen_compl_singleton isOpen_univ (mapsTo_univ _ _)
      CRHeisenberg.isAnalyticCRMapOn_koranyiInversion CRHeisenberg.contMDiffOn_koranyiInversion
      contMDiffOn_const hp, heisenbergB2_const, Pi.zero_apply, mul_zero]

end Papers.arxiv_2012_02694
