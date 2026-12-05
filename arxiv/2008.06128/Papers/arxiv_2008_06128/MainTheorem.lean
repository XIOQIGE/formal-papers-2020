module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Pelletier-Ressayre
   hidden symmetry for Littlewood-Richardson coefficients", arXiv:2008.06128,
   https://arxiv.org/abs/2008.06128, DOI: https://doi.org/10.5070/c61055382. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_06128.HookSets
public import Papers.arxiv_2008_06128.SemifieldInvolution

/-!
# The Map `f_μ`, `φ`, and Proof of the Pelletier–Ressayre Hidden Symmetry Theorem

Complete, `sorry`-free Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean
axioms of Subsections 4.6 ("The map `f_μ`"), 4.7 ("The finale"), and Section 2 ("The theorem" and
explicit 4-variable example) of Darij Grinberg, *The Pelletier--Ressayre hidden symmetry for
Littlewood--Richardson coefficients* (`lrhspr.tex`).

## Main declarations (in `Papers.arxiv_2008_06128.PelletierRessayre`)

* **Min-tropical integer map `f_μ` (`def.fZ`)**:
  `fZTau`, `fZTau_def`, `fZTau_zero`, `fZTau_mod`, `fZTau_add_nat`, `fZTau_eq_untrop_semifieldT`,
  `fZ`, `fZ_def`, `fZ_apply`, `fZ_eq_untrop_semifieldInvolution`.
* **Properties of `f_μ` (`thm.fZ.full`, `cor.thm.fZ.full2`, `lem.fZ.lr`, `lem.fZ.back`)**:
  `fZ_involutive`, `sum_fZ_add_eq`, `fZ_step_invariant`, `sum_min_sub_fZ`, `snakeSize_fZ_sub`,
  `min_fZ_sub_eq_max_sub`, `sum_sub_min_fZ`, `fZ_eq_of_eq_fZ`, `card_rmabSet_fZ`,
  `fZ_eq_of_formula`.
* **Modulo-`n` map `φ` and bridge to `f_μ` (`thm.main`, `lem.fZ.phi`)**:
  `hashMod`, `hashModFin`, `pelletierRessayreTau`, `pelletierRessayreEta`,
  `pelletierRessayrePhi`, `pelletierRessayrePhi_eq_fZ`.
* **Pelletier–Ressayre hidden symmetry theorem (`lem.finale.1`, `thm.main`)**:
  `lrCoeff_hookRectanglePartition_fZ`, `pelletierRessayrePhi_bijective`,
  `lrCoeff_pelletierRessayrePhi`, `pelletierRessayre_symmetry`.
* **Intended-domain example and sharpness witness**:
  `example_pelletierRessayre_fin4`, `exists_thmMain_n2_sharpness_witness`.

## Source correspondence

Corresponds to Sections 2, 4.6, and 4.7 of `lrhspr.tex`:
* `def.fZ`: `fZTau`, `fZ`, `fZ_eq_untrop_semifieldInvolution`.
* `thm.fZ.full`: `(a)` `fZ_involutive`, `(b)` `sum_fZ_add_eq`, `(c)` `fZ_step_invariant`,
  `(d)` `sum_min_sub_fZ`.
* `cor.thm.fZ.full2`: `(a)` `snakeSize_fZ_sub`, `(b)` `min_fZ_sub_eq_max_sub`,
  `(c)` `sum_sub_min_fZ`, `(d)` `fZ_eq_of_eq_fZ`.
* `lem.fZ.lr`: `card_rmabSet_fZ`.
* `lem.fZ.back`: `fZ_eq_of_formula`.
* `lem.fZ.phi`: `pelletierRessayrePhi_eq_fZ`.
* `lem.finale.1`: `lrCoeff_hookRectanglePartition_fZ`.
* `thm.main`: `(a)` `pelletierRessayrePhi_bijective`, `(b)` `lrCoeff_pelletierRessayrePhi`,
  and combined `pelletierRessayre_symmetry`.
* Example in §2 following `thm.main`: `example_pelletierRessayre_fin4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2008_06128.PelletierRessayre

open Papers.arxiv_2008_06128.BirationalInvolution ExtendedSchur

section FZMap

variable {n : ℕ} [NeZero n]

/-- Auxiliary tropical integer minimum `τ_{r,j}` (`def.fZ`):
`min_{k ∈ {0, …, r}} (∑_{i=0}^{k-1} γ_{j+1+i} + ∑_{i=k}^{r-1} μ_{j+1+i})`. -/
def fZTau (μ γ : Fin n → ℤ) (r : ℕ) (j : ℤ) : ℤ :=
  (Finset.range (r + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r)) fun k ↦
    (∑ i ∈ Finset.range k, periodicEntry γ (j + 1 + i)) +
      ∑ i ∈ Finset.Ico k r, periodicEntry μ (j + 1 + i)

/-- Definitional unfolding of `fZTau`. -/
theorem fZTau_def (μ γ : Fin n → ℤ) (r : ℕ) (j : ℤ) :
    fZTau μ γ r j =
      (Finset.range (r + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r)) fun k ↦
        (∑ i ∈ Finset.range k, periodicEntry γ (j + 1 + i)) +
          ∑ i ∈ Finset.Ico k r, periodicEntry μ (j + 1 + i) :=
  rfl

/-- Base evaluation `fZTau μ γ 0 j = 0`. -/
@[simp, grind =]
theorem fZTau_zero (μ γ : Fin n → ℤ) (j : ℤ) :
    fZTau μ γ 0 j = 0 := by
  simp [fZTau]

/-- Periodicity of `fZTau μ γ r j` modulo `n` in `j`. -/
theorem fZTau_mod (μ γ : Fin n → ℤ) (r : ℕ) {j j' : ℤ} (h : j % n = j' % n) :
    fZTau μ γ r j = fZTau μ γ r j' := by
  simp only [fZTau_def]
  refine congrArg (Finset.inf' _ _) (funext fun k ↦ ?_)
  have hmod : ∀ i : ℕ, (j + 1 + (i : ℤ)) % n = (j' + 1 + (i : ℤ)) % n := fun i ↦ by
    rw [add_assoc j, add_assoc j', Int.add_emod, h, ← Int.add_emod]
  have h1 : (∑ i ∈ Finset.range k, periodicEntry γ (j + 1 + i)) =
      ∑ i ∈ Finset.range k, periodicEntry γ (j' + 1 + i) :=
    Finset.sum_congr rfl fun i _ ↦ periodicEntry_eq_of_mod_eq γ (hmod i)
  have h2 : (∑ i ∈ Finset.Ico k r, periodicEntry μ (j + 1 + i)) =
      ∑ i ∈ Finset.Ico k r, periodicEntry μ (j' + 1 + i) :=
    Finset.sum_congr rfl fun i _ ↦ periodicEntry_eq_of_mod_eq μ (hmod i)
  rw [h1, h2]

/-- Shifting `j` by `n` leaves `fZTau μ γ r j` invariant. -/
@[simp, grind =]
theorem fZTau_add_nat (μ γ : Fin n → ℤ) (r : ℕ) (j : ℤ) :
    fZTau μ γ r (j + n) = fZTau μ γ r j :=
  fZTau_mod μ γ r (Int.add_emod_right j n)

private lemma untrop_sumUpTo_trop (f : ℕ → ℤ) (r : ℕ) :
    (sumUpTo (fun k ↦ MinTropical.trop (f k)) r).untrop =
      (Finset.range (r + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r)) f := by
  induction r with
  | zero =>
    change f 0 = _
    simp
  | succ r ih =>
    have hinf : (Finset.range (r + 1 + 1)).inf'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (r + 1))) f =
        min (f (r + 1))
          ((Finset.range (r + 1)).inf'
            (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r)) f) := by
      simp [Finset.range_add_one]
    rw [sumUpTo_succ, MinTropical.untrop_add, ih, MinTropical.untrop_trop, min_comm, hinf]

private lemma untrop_finset_prod_trop {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, MinTropical.trop (f i)).untrop = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MinTropical.untrop_mul, MinTropical.untrop_trop, ih,
      Finset.sum_insert ha]

private lemma periodicEntry_trop_comp (a : Fin n → ℤ) (i : ℤ) :
    periodicEntry (MinTropical.trop ∘ a) i = MinTropical.trop (periodicEntry a i) :=
  rfl

/-- Bridge connecting `fZTau` to `semifieldT` over the min-tropical semifield `MinTropical ℤ`. -/
theorem fZTau_eq_untrop_semifieldT (μ γ : Fin n → ℤ) (r : ℕ) (j : ℤ) :
    fZTau μ γ r j =
      (semifieldT (MinTropical.trop ∘ μ) (MinTropical.trop ∘ γ) r j).untrop := by
  rw [semifieldT_def]
  have hterm : (fun k ↦
      (∏ i ∈ Finset.range k, periodicEntry (MinTropical.trop ∘ γ) (j + 1 + i)) *
        (∏ i ∈ Finset.Ico k r, periodicEntry (MinTropical.trop ∘ μ) (j + 1 + i))) =
      fun k ↦ MinTropical.trop
        ((∑ i ∈ Finset.range k, periodicEntry γ (j + 1 + i)) +
          ∑ i ∈ Finset.Ico k r, periodicEntry μ (j + 1 + i)) := by
    funext k
    apply MinTropical.untrop_injective
    rw [MinTropical.untrop_mul, MinTropical.untrop_trop]
    simp_rw [periodicEntry_trop_comp]
    rw [untrop_finset_prod_trop, untrop_finset_prod_trop]
  rw [hterm, untrop_sumUpTo_trop, fZTau_def]

/-- The map `f_μ : (Fin n → ℤ) → (Fin n → ℤ)` (`def.fZ`), obtained by evaluating the birational
involution over the min-tropical semifield `(ℤ, min, +, 0)`. -/
def fZ (μ γ : Fin n → ℤ) : Fin n → ℤ :=
  fun i : Fin n ↦
    μ i + (periodicEntry μ ((i : ℕ) - 1) + fZTau μ γ (n - 1) ((i : ℕ) - 1)) -
      (periodicEntry γ ((i : ℕ) + 1) + fZTau μ γ (n - 1) ((i : ℕ) + 1))

/-- Definitional unfolding of `fZ`. -/
theorem fZ_def (μ γ : Fin n → ℤ) :
    fZ μ γ =
      fun i : Fin n ↦
        μ i + (periodicEntry μ ((i : ℕ) - 1) + fZTau μ γ (n - 1) ((i : ℕ) - 1)) -
          (periodicEntry γ ((i : ℕ) + 1) + fZTau μ γ (n - 1) ((i : ℕ) + 1)) :=
  rfl

/-- Component evaluation of `fZ μ γ` at `i : Fin n`. -/
@[simp, grind =]
theorem fZ_apply (μ γ : Fin n → ℤ) (i : Fin n) :
    fZ μ γ i =
      μ i + (periodicEntry μ ((i : ℕ) - 1) + fZTau μ γ (n - 1) ((i : ℕ) - 1)) -
        (periodicEntry γ ((i : ℕ) + 1) + fZTau μ γ (n - 1) ((i : ℕ) + 1)) :=
  rfl

/-- `fZ μ γ` is the `untrop`-unwrapping of `semifieldInvolution` on `MinTropical ℤ` (`def.fZ`). -/
theorem fZ_eq_untrop_semifieldInvolution (μ γ : Fin n → ℤ) :
    fZ μ γ = fun i : Fin n ↦
      (semifieldInvolution (MinTropical.trop ∘ μ) (MinTropical.trop ∘ γ) i).untrop := by
  ext i
  rw [fZ_apply, semifieldInvolution_apply, MinTropical.untrop_div, MinTropical.untrop_mul,
    MinTropical.untrop_mul, MinTropical.untrop_mul]
  simp only [Function.comp_apply, MinTropical.untrop_trop, periodicEntry_trop_comp,
    ← fZTau_eq_untrop_semifieldT]

private lemma trop_comp_fZ (μ γ : Fin n → ℤ) :
    MinTropical.trop ∘ fZ μ γ =
      semifieldInvolution (MinTropical.trop ∘ μ) (MinTropical.trop ∘ γ) := by
  ext i
  change MinTropical.trop (fZ μ γ i) = _
  rw [fZ_eq_untrop_semifieldInvolution, MinTropical.trop_untrop]

end FZMap

section FZProperties

variable {n : ℕ} [NeZero n]

/-- **`thm.fZ.full` (a)**: `f_μ` is an involution (`f_μ (f_μ γ) = γ`). -/
theorem fZ_involutive (μ : Fin n → ℤ) : Function.Involutive (fZ μ) := by
  intro γ
  ext i
  rw [fZ_eq_untrop_semifieldInvolution, trop_comp_fZ, semifieldInvolution_involutive]
  rfl

/-- **`thm.fZ.full` (b)**: `∑ i, f_μ(γ)_i + ∑ i, γ_i = 2 * ∑ i, μ_i`. -/
theorem sum_fZ_add_eq (μ γ : Fin n → ℤ) :
    (∑ i : Fin n, fZ μ γ i) + (∑ i : Fin n, γ i) = 2 * ∑ i : Fin n, μ i := by
  have hprod := congrArg MinTropical.untrop
    (prod_semifieldInvolution_mul (MinTropical.trop ∘ μ) (MinTropical.trop ∘ γ))
  have hsum : ∀ x : Fin n → ℤ,
      (∏ i : Fin n, MinTropical.trop (x i)).untrop = ∑ i : Fin n, x i :=
    fun x ↦ untrop_finset_prod_trop Finset.univ x
  rw [← trop_comp_fZ] at hprod
  rw [MinTropical.untrop_mul, MinTropical.untrop_pow, nsmul_eq_mul] at hprod
  simpa only [Function.comp_apply, Nat.cast_ofNat, hsum] using hprod

/-- **`thm.fZ.full` (c)**: cyclic min-tropical step invariant
`min μ_i γ_i + min (-μ_{i+1}) (-γ_{i+1}) = min μ_i (f_μ γ)_i + min (-μ_{i+1}) (-(f_μ γ)_{i+1})`
for all `i : ℤ`. -/
theorem fZ_step_invariant (μ γ : Fin n → ℤ) (i : ℤ) :
    min (periodicEntry μ i) (periodicEntry γ i) +
        min (-periodicEntry μ (i + 1)) (-periodicEntry γ (i + 1)) =
      min (periodicEntry μ i) (periodicEntry (fZ μ γ) i) +
        min (-periodicEntry μ (i + 1)) (-periodicEntry (fZ μ γ) (i + 1)) := by
  have hstep := congrArg MinTropical.untrop
    (semifieldInvolution_step_invariant (MinTropical.trop ∘ μ) (MinTropical.trop ∘ γ) i)
  rw [← trop_comp_fZ] at hstep
  simpa only [MinTropical.untrop_mul, MinTropical.untrop_add, MinTropical.untrop_inv,
    periodicEntry_trop_comp, MinTropical.untrop_trop] using hstep

/-- **`thm.fZ.full` (d)**:
`∑ i, (min μ_i γ_i - γ_i) = ∑ i, (min μ_i (f_μ γ)_i - μ_i)`. -/
theorem sum_min_sub_fZ (μ γ : Fin n → ℤ) :
    (∑ i : Fin n, (min (μ i) (γ i) - γ i)) =
      ∑ i : Fin n, (min (μ i) (fZ μ γ i) - μ i) := by
  have hprod := congrArg MinTropical.untrop
    (prod_add_div_semifieldInvolution (MinTropical.trop ∘ μ) (MinTropical.trop ∘ γ))
  rw [← trop_comp_fZ] at hprod
  have hcongr : ∀ a b c : Fin n → ℤ,
      (∏ i : Fin n, (MinTropical.trop (a i) + MinTropical.trop (b i)) /
        MinTropical.trop (c i)).untrop =
      ∑ i : Fin n, (min (a i) (b i) - c i) := by
    intro a b c
    have hfun : (fun i : Fin n ↦
        (MinTropical.trop (a i) + MinTropical.trop (b i)) / MinTropical.trop (c i)) =
        fun i : Fin n ↦ MinTropical.trop (min (a i) (b i) - c i) := by
      funext i
      apply MinTropical.untrop_injective
      simp [MinTropical.untrop_div, MinTropical.untrop_add]
    rw [Finset.prod_congr rfl fun i _ ↦ congrFun hfun i, untrop_finset_prod_trop]
  simpa only [Function.comp_apply, hcongr] using hprod

/-- **`cor.thm.fZ.full2` (a)**: `|f_μ γ| - |μ| = |μ| - |γ|`. -/
theorem snakeSize_fZ_sub (μ γ : Fin n → ℤ) :
    snakeSize (fZ μ γ) - snakeSize μ = snakeSize μ - snakeSize γ := by
  have h := sum_fZ_add_eq μ γ
  rw [snakeSize_def, snakeSize_def, snakeSize_def]
  omega

/-- **`cor.thm.fZ.full2` (b)**: adjacent step difference
`min μ_i (f_μ γ)_i - min μ_i γ_i = max μ_{i+1} (f_μ γ)_{i+1} - max μ_{i+1} γ_{i+1}`. -/
theorem min_fZ_sub_eq_max_sub (μ γ : Fin n → ℤ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    min (μ i) (fZ μ γ i) - min (μ i) (γ i) =
      max (μ ⟨(i : ℕ) + 1, hi⟩) (fZ μ γ ⟨(i : ℕ) + 1, hi⟩) -
        max (μ ⟨(i : ℕ) + 1, hi⟩) (γ ⟨(i : ℕ) + 1, hi⟩) := by
  have hstep := fZ_step_invariant μ γ (i : ℕ)
  have h1 : ∀ a : Fin n → ℤ, periodicEntry a ((i : ℕ) + 1) = a ⟨(i : ℕ) + 1, hi⟩ := by
    intro a
    simpa only [Nat.cast_add, Nat.cast_one] using periodicEntry_fin a ⟨(i : ℕ) + 1, hi⟩
  simp_rw [periodicEntry_fin, h1, min_neg_neg] at hstep
  omega

/-- **`cor.thm.fZ.full2` (c)**:
`∑ i, (μ_i - min μ_i (f_μ γ)_i + min μ_i γ_i) = ∑ i, γ_i`. -/
theorem sum_sub_min_fZ (μ γ : Fin n → ℤ) :
    (∑ i : Fin n, (μ i - min (μ i) (fZ μ γ i) + min (μ i) (γ i))) = ∑ i : Fin n, γ i := by
  have h := sum_min_sub_fZ μ γ
  have hid : (∑ i : Fin n, (μ i - min (μ i) (fZ μ γ i) + min (μ i) (γ i))) =
      (∑ i : Fin n, min (μ i) (γ i)) - ∑ i : Fin n, (min (μ i) (fZ μ γ i) - μ i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hid, ← h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **`cor.thm.fZ.full2` (d)**: symmetry `η = f_μ γ → γ = f_μ η`. -/
theorem fZ_eq_of_eq_fZ {μ γ η : Fin n → ℤ} (h : η = fZ μ γ) :
    γ = fZ μ η := by
  rw [h, fZ_involutive]

end FZProperties

section FZCardinalityAndCharacterization

variable {n : ℕ} [NeZero n]

private lemma mem_rmabSet_fZ_step (μ γ : Fin n → ℤ) (a b : ℤ) {ν : Fin n → ℤ}
    (hν : ν ∈ rmabSet μ γ a b) :
    (fun i ↦ min (μ i) (fZ μ γ i) - min (μ i) (γ i) + ν i) ∈
      rmabSet μ (fZ μ γ) b a := by
  obtain ⟨_, hμν, hμ_sz, hγν, hγ_sz⟩ := mem_rmabSet_iff.mp hν
  rw [snakeInterlaces_iff] at hμν hγν
  let η := fZ μ γ
  let ζ : Fin n → ℤ := fun i ↦ min (μ i) (η i) - min (μ i) (γ i) + ν i
  have hc1 : ∀ i : Fin n, ζ i ≤ min (μ i) (η i) := fun i ↦ by
    have h1 : ν i ≤ μ i := hμν.1 i
    have h2 : ν i ≤ γ i := hγν.1 i
    dsimp only [ζ]
    omega
  have hc2 : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n),
      max (μ ⟨(i : ℕ) + 1, hi⟩) (η ⟨(i : ℕ) + 1, hi⟩) ≤ ζ i := by
    intro i hi
    have hm1 : μ ⟨(i : ℕ) + 1, hi⟩ ≤ ν i := hμν.2 i hi
    have hm2 : γ ⟨(i : ℕ) + 1, hi⟩ ≤ ν i := hγν.2 i hi
    have hstep := min_fZ_sub_eq_max_sub μ γ i hi
    dsimp only [ζ, η]
    omega
  have hμζ : SnakeInterlaces μ ζ := by
    rw [snakeInterlaces_iff]
    refine ⟨fun i ↦ le_trans (hc1 i) (min_le_left _ _), fun i hi ↦ ?_⟩
    exact le_trans (le_max_left _ _) (hc2 i hi)
  have hηζ : SnakeInterlaces η ζ := by
    rw [snakeInterlaces_iff]
    refine ⟨fun i ↦ le_trans (hc1 i) (min_le_right _ _), fun i hi ↦ ?_⟩
    exact le_trans (le_max_right _ _) (hc2 i hi)
  have hζ : IsSnake ζ := (snakeInterlaces_imp_isSnake hηζ).2
  have hsz1 : snakeSize μ - snakeSize ζ = b := by
    have hsum := sum_sub_min_fZ μ γ
    have hrew : snakeSize μ - snakeSize ζ =
        (∑ i : Fin n, (μ i - min (μ i) (η i) + min (μ i) (γ i))) - ∑ i : Fin n, ν i := by
      simp only [snakeSize_def, ζ, η, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, hsum, ← snakeSize_def, ← snakeSize_def, hγ_sz]
  have hsz2 : snakeSize η - snakeSize ζ = a := by
    have h1 := snakeSize_fZ_sub μ γ
    change snakeSize η - snakeSize μ = snakeSize μ - snakeSize γ at h1
    omega
  exact mem_rmabSet_iff.mpr ⟨hζ, hμζ, hsz1, hηζ, hsz2⟩

/-- **`lem.fZ.lr`**: for any `μ γ : Fin n → ℤ` and `a b : ℤ`,
`|R_{μ,b,a}(f_μ(γ))| = |R_{μ,a,b}(γ)|`. -/
theorem card_rmabSet_fZ (μ γ : Fin n → ℤ) (a b : ℤ) :
    (rmabSet μ (fZ μ γ) b a).card = (rmabSet μ γ a b).card := by
  symm
  refine Finset.card_bij'
    (fun ν _ i ↦ min (μ i) (fZ μ γ i) - min (μ i) (γ i) + ν i)
    (fun ζ _ i ↦ min (μ i) (γ i) - min (μ i) (fZ μ γ i) + ζ i)
    (fun ν hν ↦ mem_rmabSet_fZ_step μ γ a b hν)
    (fun ζ hζ ↦ ?_) (fun ν _ ↦ ?_) (fun ζ _ ↦ ?_)
  · have hback := mem_rmabSet_fZ_step μ (fZ μ γ) b a hζ
    rwa [fZ_involutive] at hback
  · ext i; ring
  · ext i; ring

/-- **`lem.fZ.back`**: any `τ` and `η` satisfying the defining `min`-plus recurrences for `μ, ν`
satisfy `f_μ(ν) = η`. -/
theorem fZ_eq_of_formula (μ ν η : Fin n → ℤ) (τ : ℤ → ℤ)
    (hτ : ∀ j : ℤ, τ j =
      (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (NeZero.ne n)) fun k ↦
        (∑ i ∈ Finset.range k, periodicEntry ν (j + 1 + i)) +
          ∑ i ∈ Finset.Ico k (n - 1), periodicEntry μ (j + 1 + i))
    (hη : ∀ i : Fin n, η i =
      μ i + (periodicEntry μ ((i : ℕ) - 1) + τ ((i : ℕ) - 1)) -
        (periodicEntry ν ((i : ℕ) + 1) + τ ((i : ℕ) + 1))) :
    fZ μ ν = η := by
  have hn : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))
  have hτ_eq : ∀ j : ℤ, τ j = fZTau μ ν (n - 1) j := fun j ↦ by
    rw [hτ j, fZTau_def]
    simp_rw [hn]
  ext i
  rw [fZ_apply, hη i, hτ_eq, hτ_eq]

end FZCardinalityAndCharacterization

section HashModAndPhi

/-- The unique representative `i# ∈ {1, …, n}` congruent to `i` modulo `n` (`thm.main`). -/
def hashMod (n : ℕ) (i : ℤ) : ℤ :=
  (Int.natMod (i - 1) n : ℤ) + 1

/-- Definitional unfolding of `hashMod`. -/
theorem hashMod_def {n : ℕ} (i : ℤ) :
    hashMod n i = (Int.natMod (i - 1) n : ℤ) + 1 :=
  rfl

/-- Lower bound `1 ≤ i#`. -/
theorem one_le_hashMod {n : ℕ} (i : ℤ) : 1 ≤ hashMod n i := by
  have h : 0 ≤ (Int.natMod (i - 1) n : ℤ) := Int.natCast_nonneg _
  rw [hashMod_def]
  omega

variable {n : ℕ} [NeZero n]

/-- Upper bound `i# ≤ n`. -/
theorem hashMod_le (i : ℤ) : hashMod n i ≤ n := by
  have hlt : Int.natMod (i - 1) n < n := Int.natMod_lt (NeZero.ne n)
  rw [hashMod_def]
  omega

/-- Congruence `(i#) % n = i % n`. -/
theorem hashMod_mod (i : ℤ) : hashMod n i % n = i % n := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnat : ((Int.natMod (i - 1) n : ℕ) : ℤ) = (i - 1) % n := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
  rw [hashMod_def, hnat, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  ring_nf

/-- Uniqueness of `i#` as the element of `{1, …, n}` congruent to `i` modulo `n`. -/
theorem hashMod_eq_of_mem_Icc_of_mod_eq {i m : ℤ} (h1 : 1 ≤ m) (h2 : m ≤ n)
    (hmod : m % n = i % n) :
    m = hashMod n i := by
  have h1' : 0 ≤ m - 1 := by omega
  have h2' : m - 1 < n := by omega
  have hmod1 : (m - 1) % n = (i - 1) % n := by
    rw [Int.sub_emod, hmod, ← Int.sub_emod]
  have heq : m - 1 = ((Int.natMod (i - 1) n : ℕ) : ℤ) := by
    have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), ← hmod1,
      Int.emod_eq_of_lt h1' h2']
  rw [hashMod_def]
  omega

/-- Shift invariance `(p# + q)# = (p + q)#` (`Claim 4` of `lem.fZ.phi`). -/
theorem hashMod_hashMod_add (p q : ℤ) :
    hashMod n (hashMod n p + q) = hashMod n (p + q) := by
  symm
  refine hashMod_eq_of_mem_Icc_of_mod_eq (one_le_hashMod _) (hashMod_le _) ?_
  rw [hashMod_mod]
  conv_rhs => rw [Int.add_emod, hashMod_mod (n := n) p, ← Int.add_emod]

/-- Zero-based `Fin n` index `(i# - 1) ∈ Fin n` corresponding to 1-based `i# ∈ {1, …, n}`. -/
def hashModFin (i : ℤ) : Fin n :=
  ⟨Int.natMod (i - 1) n, Int.natMod_lt (NeZero.ne n)⟩

/-- Definitional unfolding of `hashModFin`. -/
theorem hashModFin_def (i : ℤ) :
    hashModFin (n := n) i = ⟨Int.natMod (i - 1) n, Int.natMod_lt (NeZero.ne n)⟩ :=
  rfl

/-- Evaluating `hashModFin` at `(i : ℕ) + 1` recovers `i : Fin n`. -/
@[simp, grind =]
theorem hashModFin_nat_add_one (i : Fin n) :
    hashModFin ((i : ℕ) + 1 : ℤ) = i := by
  apply Fin.ext
  dsimp only [hashModFin]
  have hsub : ((i : ℕ) + 1 : ℤ) - 1 = (i : ℕ) := by ring
  rw [hsub, Int.natMod, Int.ofNat_mod_ofNat, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt i.isLt

/-- Equal residues modulo `n` give the same `hashModFin` index. -/
theorem hashModFin_eq_of_mod_eq {i j : ℤ} (h : i % n = j % n) :
    hashModFin (n := n) i = hashModFin (n := n) j := by
  apply Fin.ext
  dsimp only [hashModFin, Int.natMod]
  have hsub : (i - 1) % n = (j - 1) % n := by rw [Int.sub_emod, h, ← Int.sub_emod]
  rw [hsub]

/-- Congruence identity `hashModFin (p# + q) = hashModFin (p + q)`. -/
theorem hashModFin_hashMod_add (p q : ℤ) :
    hashModFin (n := n) (hashMod n p + q) = hashModFin (n := n) (p + q) :=
  hashModFin_eq_of_mod_eq (by rw [Int.add_emod, hashMod_mod, ← Int.add_emod])

/-- Connecting `hashModFin` on `1`-based indices to `periodicEntry` on `0`-based indices. -/
theorem apply_hashModFin_eq_periodicEntry (a : Fin n → ℤ) (k : ℤ) :
    a (hashModFin (k + 1)) = periodicEntry a k := by
  apply congrArg a
  rw [Fin.ext_iff]
  change Int.natMod (k + 1 - 1) n = Int.natMod k n
  exact congrArg (fun t ↦ Int.natMod t n) (by ring)

/-- Auxiliary tropical minima `τ_j` in the definition of `φ` (`thm.main`):
`τ_j = min_{k ∈ {0, …, n-1}} (∑_{p=1}^k ν_{(j+p)#} + ∑_{p=k+1}^{n-1} μ_{(j+p)#})`
for `ν = ω - a`. -/
def pelletierRessayreTau (a : ℕ) (μ ω : Fin n → ℤ) (j : ℤ) : ℤ :=
  let ν := snakeSubConst ω a
  (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (NeZero.ne n)) fun k ↦
    (∑ p ∈ Finset.Ico 1 (k + 1), ν (hashModFin (j + p))) +
      ∑ p ∈ Finset.Ico (k + 1) n, μ (hashModFin (j + p))

/-- Definitional unfolding of `pelletierRessayreTau`. -/
theorem pelletierRessayreTau_def (a : ℕ) (μ ω : Fin n → ℤ) (j : ℤ) :
    pelletierRessayreTau a μ ω j =
      (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (NeZero.ne n)) fun k ↦
        (∑ p ∈ Finset.Ico 1 (k + 1), snakeSubConst ω a (hashModFin (j + p))) +
          ∑ p ∈ Finset.Ico (k + 1) n, μ (hashModFin (j + p)) :=
  rfl

/-- Periodicity `τ_{p#} = τ_p` (`Claim 5` of `lem.fZ.phi`). -/
@[simp, grind =]
theorem pelletierRessayreTau_hashMod (a : ℕ) (μ ω : Fin n → ℤ) (p : ℤ) :
    pelletierRessayreTau a μ ω (hashMod n p) = pelletierRessayreTau a μ ω p := by
  simp only [pelletierRessayreTau_def]
  refine congrArg (Finset.inf' _ _) (funext fun k ↦ ?_)
  have h1 : (∑ q ∈ Finset.Ico 1 (k + 1), snakeSubConst ω a (hashModFin (hashMod n p + q))) =
      ∑ q ∈ Finset.Ico 1 (k + 1), snakeSubConst ω a (hashModFin (p + q)) :=
    Finset.sum_congr rfl fun q _ ↦ congrArg _ (hashModFin_hashMod_add p q)
  have h2 : (∑ q ∈ Finset.Ico (k + 1) n, μ (hashModFin (hashMod n p + q))) =
      ∑ q ∈ Finset.Ico (k + 1) n, μ (hashModFin (p + q)) :=
    Finset.sum_congr rfl fun q _ ↦ congrArg _ (hashModFin_hashMod_add p q)
  rw [h1, h2]

private lemma sum_Ico_add_one_hashModFin (g : Fin n → ℤ) (j : ℤ) (a b : ℕ) :
    (∑ p ∈ Finset.Ico (a + 1) (b + 1), g (hashModFin (j + p))) =
      ∑ i ∈ Finset.Ico a b, periodicEntry g (j + i) := by
  refine Finset.sum_nbij' (fun p ↦ p - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_Ico] at hp ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro p hp
    simp only [Finset.mem_Ico] at hp
    omega
  · intro i _
    omega
  · intro p hp
    simp only [Finset.mem_Ico] at hp
    have hp1 : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by omega
    rw [hp1, ← add_assoc]
    exact apply_hashModFin_eq_periodicEntry g (j + ((p - 1 : ℕ) : ℤ))

/-- `pelletierRessayreTau` matches the min-tropical `τ` sum for `μ` and `ω - a` (`Claim 3` of
`lem.fZ.phi`). -/
theorem pelletierRessayreTau_eq_inf (a : ℕ) (μ ω : Fin n → ℤ) (j : ℤ) :
    pelletierRessayreTau a μ ω j =
      (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (NeZero.ne n)) fun k ↦
        (∑ i ∈ Finset.range k, periodicEntry (snakeSubConst ω a) (j + i)) +
          ∑ i ∈ Finset.Ico k (n - 1), periodicEntry μ (j + i) := by
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))).symm
  rw [pelletierRessayreTau_def]
  refine congrArg (Finset.inf' _ _) (funext fun k ↦ ?_)
  have h1 : (∑ p ∈ Finset.Ico 1 (k + 1), snakeSubConst ω a (hashModFin (j + p))) =
      ∑ i ∈ Finset.range k, periodicEntry (snakeSubConst ω a) (j + i) := by
    rw [← Nat.Ico_zero_eq_range]
    exact sum_Ico_add_one_hashModFin (snakeSubConst ω a) j 0 k
  have h2 : (∑ p ∈ Finset.Ico (k + 1) n, μ (hashModFin (j + p))) =
      ∑ i ∈ Finset.Ico k (n - 1), periodicEntry μ (j + i) := by
    have hico : Finset.Ico (k + 1) n = Finset.Ico (k + 1) ((n - 1) + 1) :=
      congrArg (Finset.Ico (k + 1)) hn
    rw [hico]
    exact sum_Ico_add_one_hashModFin μ j k (n - 1)
  rw [h1, h2]

/-- Intermediate tuple `η` in the definition of `φ` (`thm.main`):
`η_i = μ_{i#} + (μ_{(i-1)#} + τ_{(i-1)#}) - (ν_{(i+1)#} + τ_{(i+1)#})`. -/
def pelletierRessayreEta (a : ℕ) (μ ω : Fin n → ℤ) : Fin n → ℤ :=
  let ν := snakeSubConst ω a
  fun i : Fin n ↦
    let i1 : ℤ := (i : ℕ) + 1
    μ (hashModFin i1) +
        (μ (hashModFin (i1 - 1)) + pelletierRessayreTau a μ ω (hashMod n (i1 - 1))) -
      (ν (hashModFin (i1 + 1)) + pelletierRessayreTau a μ ω (hashMod n (i1 + 1)))

/-- Definitional unfolding of `pelletierRessayreEta`. -/
theorem pelletierRessayreEta_def (a : ℕ) (μ ω : Fin n → ℤ) :
    pelletierRessayreEta a μ ω =
      fun i : Fin n ↦
        let i1 : ℤ := (i : ℕ) + 1
        μ (hashModFin i1) +
            (μ (hashModFin (i1 - 1)) + pelletierRessayreTau a μ ω (hashMod n (i1 - 1))) -
          (snakeSubConst ω a (hashModFin (i1 + 1)) +
            pelletierRessayreTau a μ ω (hashMod n (i1 + 1))) :=
  rfl

/-- Component evaluation of `pelletierRessayreEta`. -/
@[simp, grind =]
theorem pelletierRessayreEta_apply (a : ℕ) (μ ω : Fin n → ℤ) (i : Fin n) :
    pelletierRessayreEta a μ ω i =
      let i1 : ℤ := (i : ℕ) + 1
      μ (hashModFin i1) +
          (μ (hashModFin (i1 - 1)) + pelletierRessayreTau a μ ω (hashMod n (i1 - 1))) -
        (snakeSubConst ω a (hashModFin (i1 + 1)) +
          pelletierRessayreTau a μ ω (hashMod n (i1 + 1))) :=
  rfl

/-- The Pelletier–Ressayre bijection `φ : (Fin n → ℤ) → (Fin n → ℤ)` (`thm.main`), sending
`ω` to `η + b`. -/
def pelletierRessayrePhi (a b : ℕ) (μ ω : Fin n → ℤ) : Fin n → ℤ :=
  snakeAddConst (pelletierRessayreEta a μ ω) b

/-- Definitional unfolding of `pelletierRessayrePhi`. -/
theorem pelletierRessayrePhi_def (a b : ℕ) (μ ω : Fin n → ℤ) :
    pelletierRessayrePhi a b μ ω = snakeAddConst (pelletierRessayreEta a μ ω) b :=
  rfl

/-- Component evaluation of `pelletierRessayrePhi`. -/
@[simp, grind =]
theorem pelletierRessayrePhi_apply (a b : ℕ) (μ ω : Fin n → ℤ) (i : Fin n) :
    pelletierRessayrePhi a b μ ω i = pelletierRessayreEta a μ ω i + b :=
  rfl

/-- **`lem.fZ.phi`**: `φ(ω) = f_μ(ω - a) + b` for every `ω : Fin n → ℤ`. -/
theorem pelletierRessayrePhi_eq_fZ (a b : ℕ) (μ ω : Fin n → ℤ) :
    pelletierRessayrePhi a b μ ω = snakeAddConst (fZ μ (snakeSubConst ω a)) b := by
  have hf : fZ μ (snakeSubConst ω a) = pelletierRessayreEta a μ ω := by
    refine fZ_eq_of_formula μ (snakeSubConst ω a) (pelletierRessayreEta a μ ω)
      (fun j ↦ pelletierRessayreTau a μ ω (j + 1)) ?_ ?_
    · intro j
      rw [pelletierRessayreTau_eq_inf]
    · intro i
      dsimp only [pelletierRessayreEta]
      have htau : (((i : ℕ) : ℤ) - 1) + 1 = ((i : ℕ) : ℤ) + 1 - 1 := by ring
      have h2 : (((i : ℕ) : ℤ) + 1 + 1) = (((i : ℕ) : ℤ) + 1) + 1 := by ring
      have hμ0 : μ (hashModFin (((i : ℕ) : ℤ) + 1)) = μ i := by
        rw [hashModFin_nat_add_one]
      have hμm1 : μ (hashModFin (((i : ℕ) : ℤ) + 1 - 1)) = periodicEntry μ ((i : ℕ) - 1) := by
        rw [← htau]
        exact apply_hashModFin_eq_periodicEntry μ ((i : ℕ) - 1)
      have hνp1 : snakeSubConst ω a (hashModFin (((i : ℕ) : ℤ) + 1 + 1)) =
          periodicEntry (snakeSubConst ω a) ((i : ℕ) + 1) := by
        rw [h2]
        exact apply_hashModFin_eq_periodicEntry (snakeSubConst ω a) ((i : ℕ) + 1)
      rw [pelletierRessayreTau_hashMod, pelletierRessayreTau_hashMod, hμ0, hμm1, hνp1, htau]
  rw [pelletierRessayrePhi_def, hf]

end HashModAndPhi

section MainTheoremSection

/-- **`lem.finale.1`**: for `2 ≤ n`, `μ ∈ Par[n]`, `a, b : ℕ`, and `λ : Fin n → ℤ`,
`c^{λ + a}_{(a+b, a^{n-2}), μ} = c^{f_μ(λ) + b}_{(a+b, b^{n-2}), μ}`. -/
theorem lrCoeff_hookRectanglePartition_fZ {n : ℕ} (hn2 : 2 ≤ n) {μ : Fin n → ℕ}
    (hμ : IsNonnegSnake μ) (a b : ℕ) (lam : Fin n → ℤ) :
    lrCoeff (hookRectanglePartition n a b) μ (snakeAddConst lam a) =
      lrCoeff (hookRectanglePartition n b a) μ
        (snakeAddConst (@fZ n ⟨by omega⟩ (fun i ↦ (μ i : ℤ)) lam) b) := by
  have : NeZero n := ⟨by omega⟩
  apply Int.natCast_inj.mp
  rw [lrCoeff_hookRectanglePartition_eq hn2 hμ a b (snakeAddConst lam a),
    lrCoeff_hookRectanglePartition_eq hn2 hμ b a (snakeAddConst (fZ (fun i ↦ (μ i : ℤ)) lam) b),
    snakeSubConst_snakeAddConst, snakeSubConst_snakeAddConst,
    card_rmabSet_fZ _ lam a b, card_rmabSet_fZ _ lam ((a : ℤ) - 1) ((b : ℤ) - 1)]

/-- **`thm.main` (a)**: the Pelletier–Ressayre map `φ = pelletierRessayrePhi a b μ` is a bijection
from `Fin n → ℤ` to `Fin n → ℤ` (for all `1 ≤ n` and any `μ : Fin n → ℤ`). -/
theorem pelletierRessayrePhi_bijective {n : ℕ} [NeZero n] (a b : ℕ) (μ : Fin n → ℤ) :
    Function.Bijective (pelletierRessayrePhi a b μ) := by
  have hcomp : pelletierRessayrePhi a b μ =
      (fun x ↦ snakeAddConst x b) ∘ fZ μ ∘ (fun x ↦ snakeSubConst x a) := by
    funext ω
    exact pelletierRessayrePhi_eq_fZ a b μ ω
  have hsub : Function.Bijective (fun x : Fin n → ℤ ↦ snakeSubConst x a) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun x ↦ snakeAddConst x a,
        fun x ↦ snakeAddConst_snakeSubConst x a,
        fun x ↦ snakeSubConst_snakeAddConst x a⟩
  have hadd : Function.Bijective (fun x : Fin n → ℤ ↦ snakeAddConst x b) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun x ↦ snakeSubConst x b,
        fun x ↦ snakeSubConst_snakeAddConst x b,
        fun x ↦ snakeAddConst_snakeSubConst x b⟩
  rw [hcomp]
  exact hadd.comp ((fZ_involutive μ).bijective.comp hsub)

/-- **`thm.main` (b)**: for `2 ≤ n`, `a, b : ℕ`, `μ ∈ Par[n]`, and any `ω : Fin n → ℤ`,
`c^ω_{(a+b, a^{n-2}), μ} = c^{φ(ω)}_{(a+b, b^{n-2}), μ}`. -/
theorem lrCoeff_pelletierRessayrePhi {n : ℕ} (hn2 : 2 ≤ n) {μ : Fin n → ℕ}
    (hμ : IsNonnegSnake μ) (a b : ℕ) (ω : Fin n → ℤ) :
    lrCoeff (hookRectanglePartition n a b) μ ω =
      lrCoeff (hookRectanglePartition n b a) μ
        (@pelletierRessayrePhi n ⟨by omega⟩ a b (fun i ↦ (μ i : ℤ)) ω) := by
  have : NeZero n := ⟨by omega⟩
  rw [pelletierRessayrePhi_eq_fZ]
  conv_lhs => rw [← snakeAddConst_snakeSubConst ω a]
  exact lrCoeff_hookRectanglePartition_fZ hn2 hμ a b (snakeSubConst ω a)

/-- **Main Theorem (Pelletier–Ressayre hidden symmetry, `thm.main`)**: for `n ≥ 2`, `a, b : ℕ`,
`α = (a+b, a^{n-2})`, `β = (a+b, b^{n-2})`, and `μ ∈ Par[n]`, `φ` is a bijection on `ℤ^n`
satisfying `c^ω_{α, μ} = c^{φ(ω)}_{β, μ}` for all `ω ∈ ℤ^n`. -/
theorem pelletierRessayre_symmetry {n : ℕ} (hn2 : 2 ≤ n) {μ : Fin n → ℕ}
    (hμ : IsNonnegSnake μ) (a b : ℕ) :
    Function.Bijective (@pelletierRessayrePhi n ⟨by omega⟩ a b (fun i ↦ (μ i : ℤ))) ∧
      ∀ ω : Fin n → ℤ,
        lrCoeff (hookRectanglePartition n a b) μ ω =
          lrCoeff (hookRectanglePartition n b a) μ
            (@pelletierRessayrePhi n ⟨by omega⟩ a b (fun i ↦ (μ i : ℤ)) ω) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨pelletierRessayrePhi_bijective a b _, lrCoeff_pelletierRessayrePhi hn2 hμ a b⟩

end MainTheoremSection

section Witnesses

private theorem isNonnegSnake_fin4_2100 : IsNonnegSnake (![2, 1, 0, 0] : Fin 4 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem isNonnegSnake_fin4_5320 : IsNonnegSnake (![5, 3, 2, 0] : Fin 4 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem isNonnegSnake_fin4_5551 : IsNonnegSnake (![5, 5, 5, 1] : Fin 4 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Intended-domain Example witness (`thm.main` Example, §2)**:
at `n = 4`, `a = 1`, `b = 4`, `α = (5, 1, 1, 0)`, `β = (5, 4, 4, 0)`, `μ = (2, 1, 0, 0) ∈ Par[4]`,
and `ω = (5, 3, 2, 0) ∈ Par[4]`, we have `φ(ω) = (5, 5, 5, 1) ∈ Par[4]`, `φ(ω) ≠ ω`,
and `c^ω_{α, μ} = c^{φ(ω)}_{β, μ} = 1`. -/
theorem example_pelletierRessayre_fin4 :
    let μ : Fin 4 → ℕ := ![2, 1, 0, 0]
    let μZ : Fin 4 → ℤ := fun i ↦ (μ i : ℤ)
    let ωN : Fin 4 → ℕ := ![5, 3, 2, 0]
    let ω : Fin 4 → ℤ := fun i ↦ (ωN i : ℤ)
    let ω'N : Fin 4 → ℕ := ![5, 5, 5, 1]
    let ω' : Fin 4 → ℤ := fun i ↦ (ω'N i : ℤ)
    IsNonnegSnake (hookRectanglePartition 4 1 4) ∧
      IsNonnegSnake (hookRectanglePartition 4 4 1) ∧
      IsNonnegSnake μ ∧ IsNonnegSnake ωN ∧ IsNonnegSnake ω'N ∧
      pelletierRessayrePhi 1 4 μZ ω = ω' ∧
      ω' ≠ ω ∧
      lrCoeff (hookRectanglePartition 4 1 4) μ ω = 1 ∧
      lrCoeff (hookRectanglePartition 4 4 1) μ ω' = 1 := by
  let μ : Fin 4 → ℕ := ![2, 1, 0, 0]
  let μZ : Fin 4 → ℤ := fun i ↦ (μ i : ℤ)
  let ωN : Fin 4 → ℕ := ![5, 3, 2, 0]
  let ω : Fin 4 → ℤ := fun i ↦ (ωN i : ℤ)
  let ω'N : Fin 4 → ℕ := ![5, 5, 5, 1]
  let ω' : Fin 4 → ℤ := fun i ↦ (ω'N i : ℤ)
  have hphi : pelletierRessayrePhi 1 4 μZ ω = ω' := by
    ext i
    fin_cases i <;> decide
  have hne : ω' ≠ ω := by
    intro h
    have h1 := congrFun h 1
    revert h1
    decide
  have hsub : snakeSubConst ω 1 = ![4, 2, 1, -1] := by
    ext i
    fin_cases i <;> decide
  have hr1 : rmabSet μZ ![4, 2, 1, -1] 1 4 = {![2, 1, 0, -1]} := by
    ext ν
    rw [Finset.mem_singleton, mem_rmabSet_iff]
    constructor
    · rintro ⟨_, hμν, hsz1, hγν, _⟩
      rw [snakeInterlaces_iff] at hμν hγν
      have hμ0 : ν 0 ≤ 2 := by simpa [μZ, μ] using hμν.1 0
      have hμ1 : ν 1 ≤ 1 := by simpa [μZ, μ] using hμν.1 1
      have hμ2 : ν 2 ≤ 0 := by simpa [μZ, μ] using hμν.1 2
      have hμ3 : (0 : ℤ) ≤ ν 2 := by simpa [μZ, μ] using hμν.2 2 (by decide)
      have hγ1 : (2 : ℤ) ≤ ν 0 := by simpa using hγν.2 0 (by decide)
      have hγ2 : (1 : ℤ) ≤ ν 1 := by simpa using hγν.2 1 (by decide)
      have hsum_mu : snakeSize μZ = 3 := by decide
      have hsum_nu : snakeSize ν = ν 0 + ν 1 + ν 2 + ν 3 := by
        rw [snakeSize_def, Fin.sum_univ_four]
      rw [hsum_mu, hsum_nu] at hsz1
      ext i
      fin_cases i <;> dsimp <;> omega
    · rintro rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · rw [snakeInterlaces_iff]
        refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases i <;> decide
        · fin_cases i
          · simp [μZ, μ]
          · simp [μZ, μ]
          · simp [μZ, μ]
          · exact absurd hi (by decide)
      · decide
      · rw [snakeInterlaces_iff]
        refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases i <;> decide
        · fin_cases i
          · simp
          · simp
          · simp
          · exact absurd hi (by decide)
      · decide
  have hr2 : rmabSet μZ ![4, 2, 1, -1] 0 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    obtain ⟨_, hμν, hsz1, hγν, _⟩ := mem_rmabSet_iff.mp hν
    rw [snakeInterlaces_iff] at hμν hγν
    have hμ0 : ν 0 ≤ 2 := by simpa [μZ, μ] using hμν.1 0
    have hμ1 : ν 1 ≤ 1 := by simpa [μZ, μ] using hμν.1 1
    have hμ2 : ν 2 ≤ 0 := by simpa [μZ, μ] using hμν.1 2
    have hγ3 : ν 3 ≤ -1 := by simpa using hγν.1 3
    have hsum_mu : snakeSize μZ = 3 := by decide
    have hsum_nu : snakeSize ν = ν 0 + ν 1 + ν 2 + ν 3 := by
      rw [snakeSize_def, Fin.sum_univ_four]
    rw [hsum_mu, hsum_nu] at hsz1
    omega
  have hlr : (lrCoeff (hookRectanglePartition 4 1 4) μ ω : ℤ) = 1 := by
    rw [lrCoeff_hookRectanglePartition_eq (by decide) isNonnegSnake_fin4_2100 1 4 ω]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show (1 : ℤ) - 1 = 0 from rfl, show (4 : ℤ) - 1 = 3 from rfl, hsub, hr1, hr2]
    norm_num
  have hlr_val : lrCoeff (hookRectanglePartition 4 1 4) μ ω = 1 := by omega
  have hlr' : lrCoeff (hookRectanglePartition 4 4 1) μ ω' = 1 := by
    rw [← hphi, ← lrCoeff_pelletierRessayrePhi (n := 4) (by decide) isNonnegSnake_fin4_2100 1 4 ω,
      hlr_val]
  exact ⟨isNonnegSnake_hookRectanglePartition 4 1 4,
    isNonnegSnake_hookRectanglePartition 4 4 1,
    isNonnegSnake_fin4_2100, isNonnegSnake_fin4_5320, isNonnegSnake_fin4_5551,
    hphi, hne, hlr_val, hlr'⟩

/-- **Hypothesis-sharpness witness (`thm.main` (b))**: `2 ≤ n` cannot be dropped in
`lrCoeff_pelletierRessayrePhi` or `lrCoeff_hookRectanglePartition_fZ`: at `n = 1`, `a = 1`, `b = 2`,
`μ = ![0]`, and `ω = ![3]`, `lrCoeff α μ ω = 1 ≠ 0 = lrCoeff β μ (φ ω)`. -/
theorem exists_thmMain_n2_sharpness_witness :
    lrCoeff (hookRectanglePartition 1 1 2) ![0] ![3] ≠
      lrCoeff (hookRectanglePartition 1 2 1) ![0]
        (pelletierRessayrePhi 1 2 (fun i : Fin 1 ↦ ((![0] : Fin 1 → ℕ) i : ℤ)) ![3]) := by
  have hmu_anti : IsNonnegSnake (![0] : Fin 1 → ℕ) := fun i j _ ↦ by
    fin_cases i; fin_cases j; exact le_rfl
  have h3_anti : IsNonnegSnake (![3] : Fin 1 → ℕ) := fun i j _ ↦ by
    fin_cases i; fin_cases j; exact le_rfl
  have hα_anti : IsNonnegSnake (hookRectanglePartition 1 1 2) :=
    isNonnegSnake_hookRectanglePartition 1 1 2
  have hmu_anti' : Antitone (![0] : Fin 1 → ℕ) := hmu_anti
  have h3_anti' : Antitone (![3] : Fin 1 → ℕ) := h3_anti
  have hα_anti' : Antitone (hookRectanglePartition 1 1 2) := hα_anti
  have hbot : YoungDiagram.ofRowLensFin (![0] : Fin 1 → ℕ) hmu_anti = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    change (YoungDiagram.ofRowLensFin (![0] : Fin 1 → ℕ) hmu_anti').rowLen i =
      (⊥ : YoungDiagram).rowLen i
    by_cases hi : i < 1
    · rw [YoungDiagram.rowLen_ofRowLensFin _ hmu_anti' ⟨i, hi⟩, YoungDiagram.rowLen_bot]
      obtain rfl : i = 0 := by omega
      rfl
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hmu_anti' (not_lt.mp hi),
        YoungDiagram.rowLen_bot]
  have hdiag : YoungDiagram.ofRowLensFin (![3] : Fin 1 → ℕ) h3_anti =
      YoungDiagram.ofRowLensFin (hookRectanglePartition 1 1 2) hα_anti := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    change (YoungDiagram.ofRowLensFin (![3] : Fin 1 → ℕ) h3_anti').rowLen i =
      (YoungDiagram.ofRowLensFin (hookRectanglePartition 1 1 2) hα_anti').rowLen i
    by_cases hi : i < 1
    · rw [YoungDiagram.rowLen_ofRowLensFin _ h3_anti' ⟨i, hi⟩,
        YoungDiagram.rowLen_ofRowLensFin _ hα_anti' ⟨i, hi⟩]
      obtain rfl : i = 0 := by omega
      rfl
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ h3_anti' (not_lt.mp hi),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hα_anti' (not_lt.mp hi)]
  have hL : lrCoeff (hookRectanglePartition 1 1 2) ![0] ![3] = 1 := by
    have hcast : (![3] : Fin 1 → ℤ) = fun i ↦ ((![3] : Fin 1 → ℕ) i : ℤ) := by
      ext i; fin_cases i; rfl
    rw [hcast, lrCoeff_eq_natCard hα_anti hmu_anti h3_anti, hbot,
      TauCeti.natCard_lrTableau_bot_right, ite_eq_left hdiag]
  have hphi : pelletierRessayrePhi 1 2 (fun i : Fin 1 ↦ ((![0] : Fin 1 → ℕ) i : ℤ)) ![3] =
      ![0] := by
    ext i
    fin_cases i
    decide
  have hR : lrCoeff (hookRectanglePartition 1 2 1) ![0] ![0] = 0 := by
    refine lrCoeff_eq_zero_of_size_ne (isNonnegSnake_hookRectanglePartition 1 2 1) hmu_anti ?_
    decide
  rw [hL, hphi, hR]
  decide

end Witnesses

end Papers.arxiv_2008_06128.PelletierRessayre
