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

public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Pieri
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Snakes, Alternants, and Extended Schur Laurent Polynomials

Formalization of Sections 4.1–4.3 ("From the life of snakes" and
"$h_k^+$, $h_k^-$ and the Pieri rule") of Darij Grinberg,
*The Pelletier--Ressayre hidden symmetry for Littlewood--Richardson coefficients*
(`lrhspr.tex`), built directly on top of
`PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Pieri` and
`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson`.

## Main declarations (in `Papers.arxiv_2008_06128.PelletierRessayre`)

* **Laurent ring monomial `x_Π` (`def.laurent`)**:
  `xProd`, `xProdUnit`, `xProdZPow`, `xProd_eq_toLaurentAlgHom`, `isUnit_xProd`,
  `val_zpow_xProdUnit`, `coe_zpow_isUnit_xProd`, `xProdZPow_add`, `xProdZPow_natCast`,
  `invertLaurent_xProdZPow`, `renameLaurent_xProdZPow`.
* **Snakes and elementary operations (`def.snakes`, `prop.snakes.trivia`)**:
  `IsSnake`, `IsNonnegSnake`, `isSnake_zero`, `isNonnegSnake_zero`, `snakeAddConst`,
  `snakeSubConst`, `snakeDual`, `snakeRho`, `snakeRho_isSnake`, `add_snakeRho_eq_schurBeta`,
  `IsSnake.add_const`, `IsSnake.sub_const`, `IsSnake.dual`, `snakeAddConst_zero`,
  `snakeSubConst_zero`, `snakeAddConst_add`, `snakeAddConst_add_const`,
  `snakeSubConst_snakeAddConst`, `snakeAddConst_snakeSubConst`, `snakeDual_snakeDual`.
* **Laurent alternants (`def.alt`, `prop.alt`, `lem.alt.rho-reg`, `lem.alt.move`, `lem.alt.L`)**:
  `alternantLaurent`, `alternantLaurent_eq_sum`, `alternantLaurent_eq_det_row`,
  `alternantLaurent_eq_det_col`, `alternantLaurent_rho_eq_prod_sub`,
  `isRegular_alternantLaurent_rho`, `alternantLaurent_add_const`,
  `exists_mul_alternantLaurent_rho`.
* **Extended Schur Laurent polynomials (`def.alt.sbar`, `lem.alt.sbar`, `lem.alt.smove`,
  `lem.alt.lrr`, `lem.alt.linind`, `lem.alt.inverses`)**:
  `schurLaurentBar`, `alternantLaurent_rho_mul_schurLaurentBar`, `eq_schurLaurentBar_of_mul_eq`,
  `schurLaurentBar_of_nonneg`, `schurLaurentBar_of_youngDiagram`, `schurLaurentBar_add_const`,
  `schurLaurentBar_mul_schurLaurentBar_youngDiagram`, `schurLaurentBar_mul_schurLaurentBar_nonneg`,
  `injOn_rowLen_ofPartition`, `linearIndependent_schurLaurentBar`,
  `invertLaurent_schurLaurentBar`.
* **Complete homogeneous Laurent polynomials and Pieri rules (`def.hkpm`, `lem.alt.h`,
  `def.size-snake`, `def.horstr`, `prop.size-snake.easies`, `prop.horstr.easies`,
  `prop.alt.pieri1`, `prop.alt.pieri2`)**:
  `schurLaurentBar_single_nat`, `isNonnegSnake_single`, `snakeSize`, `snakeSize_add`,
  `snakeSize_addConst`, `snakeSize_subConst`, `snakeSize_dual`, `snakeInterlaces_imp_isSnake`,
  `snakeInterlaces_dual_iff`, `snakeInterlaces_addConst_iff`, `mem_pieriPlusFinset_iff_snakeSize`,
  `mem_pieriMinusFinset_iff_snakeSize`, `hPlusLaurent_mul_schurLaurentBar`,
  `hMinusLaurent_mul_schurLaurentBar`.
* **Non-vacuity and sharpness witnesses**:
  `exists_schurLaurentBar_pieri_witness`, `exists_laurentSchur_sharpness_witness`.

## Source correspondence

Corresponds to Sections 4.1–4.3 of `lrhspr.tex`:
* `def.laurent`: Laurent ring `AddMonoidAlgebra R (Fin n →₀ ℤ)`, `TauCeti.toLaurentAlgHom`,
  and `xProd` / `xProdZPow`.
* `def.snakes`, `prop.snakes.trivia`: `IsSnake`, `IsNonnegSnake`, `snakeAddConst`,
  `snakeSubConst`, `snakeDual`, `snakeRho`, and their basic identities.
* `def.alt`, `prop.alt`: `alternantLaurent` and determinantal identities.
* `lem.alt.rho-reg`: `isRegular_alternantLaurent_rho` (over any `[CommRing R]`).
* `lem.alt.move`: `alternantLaurent_add_const`.
* `lem.alt.L`: `exists_mul_alternantLaurent_rho`.
* `def.alt.sbar`: `schurLaurentBar`, `alternantLaurent_rho_mul_schurLaurentBar`,
  `eq_schurLaurentBar_of_mul_eq`.
* `lem.alt.sbar`: `schurLaurentBar_of_nonneg`, `schurLaurentBar_of_youngDiagram`.
* `lem.alt.smove`: `schurLaurentBar_add_const`.
* `lem.alt.lrr`: `schurLaurentBar_mul_schurLaurentBar_youngDiagram`,
  `schurLaurentBar_mul_schurLaurentBar_nonneg`.
* `lem.alt.linind`: `linearIndependent_schurLaurentBar`.
* `lem.alt.inverses`: `invertLaurent_schurLaurentBar`.
* `def.hkpm`: `ExtendedSchur.hPlusLaurent`, `ExtendedSchur.hMinusLaurent`.
* `lem.alt.h`: `schurLaurentBar_single_nat` (requiring `[NeZero n]`).
* `def.size-snake`, `prop.size-snake.easies`: `snakeSize` and identities.
* `def.horstr`, `prop.horstr.easies`: `ExtendedSchur.SnakeInterlaces` and properties.
* `prop.alt.pieri1`, `prop.alt.pieri2`: `hPlusLaurent_mul_schurLaurentBar`,
  `hMinusLaurent_mul_schurLaurentBar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2008_06128.PelletierRessayre

open ExtendedSchur Finset

section LaurentMonomials

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The product `x_Π = ∏ i, X_i` of all `n` Laurent variables in `AddMonoidAlgebra R (Fin n →₀ ℤ)`
(`def.laurent` (b)). -/
noncomputable def xProd : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  ∏ i : Fin n, TauCeti.laurentVar (R := R) i 1

/-- Unfolding lemma for `xProd`. -/
theorem xProd_def :
    xProd n R = ∏ i : Fin n, TauCeti.laurentVar (R := R) i 1 :=
  rfl

/-- `xProd n R` bundled as a unit in `(AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ`. -/
noncomputable def xProdUnit : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ :=
  ∏ i : Fin n, TauCeti.laurentVarUnit (R := R) i

/-- Unfolding lemma for `xProdUnit`. -/
theorem xProdUnit_def :
    xProdUnit n R = ∏ i : Fin n, TauCeti.laurentVarUnit (R := R) i :=
  rfl

/-- The `d`-th integer power `x_Π ^ d = ∏ i, X_i ^ d` (`d : ℤ`) in
`AddMonoidAlgebra R (Fin n →₀ ℤ)`. -/
noncomputable def xProdZPow (d : ℤ) : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  ∏ i : Fin n, TauCeti.laurentVar (R := R) i d

/-- Unfolding lemma for `xProdZPow`. -/
theorem xProdZPow_def (d : ℤ) :
    xProdZPow n R d = ∏ i : Fin n, TauCeti.laurentVar (R := R) i d :=
  rfl

/-- Underlying Laurent polynomial of `xProdUnit n R`. -/
@[simp, grind =]
theorem val_xProdUnit :
    ((xProdUnit n R : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) : AddMonoidAlgebra R (Fin n →₀ ℤ)) =
      xProd n R := by
  rw [xProdUnit_def, Units.coe_prod, xProd_def]
  exact Finset.prod_congr rfl fun i _ ↦ TauCeti.val_laurentVarUnit i

/-- `xProd n R` lies in the polynomial subring `TauCeti.toLaurentAlgHom` (`def.laurent` (b)). -/
theorem xProd_eq_toLaurentAlgHom :
    xProd n R = TauCeti.toLaurentAlgHom (∏ i : Fin n, MvPolynomial.X i) := by
  rw [xProd_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (TauCeti.toLaurentAlgHom_X i).symm

/-- `xProd n R` is a unit in `AddMonoidAlgebra R (Fin n →₀ ℤ)`. -/
theorem isUnit_xProd : IsUnit (xProd n R) :=
  ⟨xProdUnit n R, val_xProdUnit n R⟩

/-- Integer powers of `xProdUnit n R` coerce to `xProdZPow n R d`. -/
@[simp, grind =]
theorem val_zpow_xProdUnit (d : ℤ) :
    ((xProdUnit n R ^ d : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
      AddMonoidAlgebra R (Fin n →₀ ℤ)) = xProdZPow n R d := by
  rw [xProdUnit_def, ← Finset.prod_zpow, Units.coe_prod, xProdZPow_def]
  exact Finset.prod_congr rfl fun i _ ↦ TauCeti.val_zpow_laurentVarUnit i d

/-- Integer powers of `(isUnit_xProd n R).unit` coerce to `xProdZPow n R d`. -/
@[simp, grind =]
theorem coe_zpow_isUnit_xProd (d : ℤ) :
    (((isUnit_xProd n R).unit ^ d : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
      AddMonoidAlgebra R (Fin n →₀ ℤ)) = xProdZPow n R d := by
  have hu : (isUnit_xProd n R).unit = xProdUnit n R :=
    Units.ext (by simp [val_xProdUnit])
  rw [hu, val_zpow_xProdUnit]

/-- At exponent `0`, `xProdZPow n R 0 = 1`. -/
@[simp, grind =]
theorem xProdZPow_zero : xProdZPow n R 0 = 1 := by
  rw [xProdZPow_def]
  exact Finset.prod_eq_one fun i _ ↦ TauCeti.laurentVar_zero i

/-- At exponent `1`, `xProdZPow n R 1 = xProd n R`. -/
@[simp, grind =]
theorem xProdZPow_one : xProdZPow n R 1 = xProd n R :=
  rfl

/-- Exponent addition law for `xProdZPow`. -/
theorem xProdZPow_add (a b : ℤ) :
    xProdZPow n R (a + b) = xProdZPow n R a * xProdZPow n R b := by
  rw [xProdZPow_def, xProdZPow_def, xProdZPow_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ TauCeti.laurentVar_add i a b

/-- Right inverse identity `x_Π ^ d * x_Π ^ (-d) = 1`. -/
@[simp, grind =]
theorem xProdZPow_mul_neg_self (d : ℤ) :
    xProdZPow n R d * xProdZPow n R (-d) = 1 := by
  rw [← xProdZPow_add, add_neg_cancel, xProdZPow_zero]

/-- Left inverse identity `x_Π ^ (-d) * x_Π ^ d = 1`. -/
@[simp, grind =]
theorem xProdZPow_neg_mul_self (d : ℤ) :
    xProdZPow n R (-d) * xProdZPow n R d = 1 := by
  rw [← xProdZPow_add, neg_add_cancel, xProdZPow_zero]

/-- Natural-number powers of `xProd n R` agree with `xProdZPow`. -/
theorem xProdZPow_natCast (m : ℕ) :
    xProdZPow n R m = xProd n R ^ m := by
  rw [xProdZPow_def, xProd_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.laurentVar_pow, mul_one]

/-- Every integer power `xProdZPow n R d` is a unit. -/
theorem isUnit_xProdZPow (d : ℤ) : IsUnit (xProdZPow n R d) :=
  ⟨xProdUnit n R ^ d, val_zpow_xProdUnit n R d⟩

/-- `TauCeti.invertLaurent` negates the exponent of `xProdZPow`. -/
@[simp, grind =]
theorem invertLaurent_xProdZPow (d : ℤ) :
    TauCeti.invertLaurent (xProdZPow n R d) = xProdZPow n R (-d) := by
  rw [xProdZPow_def, xProdZPow_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ TauCeti.invertLaurent_laurentVar i d

/-- `TauCeti.renameLaurent` fixes `xProdZPow`. -/
@[simp, grind =]
theorem renameLaurent_xProdZPow (σ : Equiv.Perm (Fin n)) (d : ℤ) :
    TauCeti.renameLaurent σ (xProdZPow n R d) = xProdZPow n R d := by
  rw [xProdZPow_def, map_prod]
  simp_rw [TauCeti.renameLaurent_laurentVar]
  exact Equiv.prod_comp σ fun j ↦ TauCeti.laurentVar (R := R) j d

end LaurentMonomials

section Snakes

variable {n : ℕ}

/-- A **snake** (`def.snakes` (a)): a weakly decreasing `n`-tuple `lam : Fin n → ℤ`. -/
def IsSnake (lam : Fin n → ℤ) : Prop :=
  Antitone lam

/-- Unfolding characterization of `IsSnake`. -/
@[simp, grind =]
theorem isSnake_iff {lam : Fin n → ℤ} : IsSnake lam ↔ Antitone lam :=
  Iff.rfl

/-- A **nonnegative snake** (`def.snakes` (b)): a weakly decreasing `n`-tuple `lam : Fin n → ℕ`,
corresponding to a partition in `Par[n]`. -/
def IsNonnegSnake (lam : Fin n → ℕ) : Prop :=
  Antitone lam

/-- Unfolding characterization of `IsNonnegSnake`. -/
@[simp, grind =]
theorem isNonnegSnake_iff {lam : Fin n → ℕ} : IsNonnegSnake lam ↔ Antitone lam :=
  Iff.rfl

/-- The zero tuple `0 : Fin n → ℤ` is a snake. -/
theorem isSnake_zero : IsSnake (0 : Fin n → ℤ) :=
  fun _ _ _ ↦ le_rfl

/-- The zero tuple `0 : Fin n → ℕ` is a nonnegative snake. -/
theorem isNonnegSnake_zero : IsNonnegSnake (0 : Fin n → ℕ) :=
  fun _ _ _ ↦ le_rfl

/-- Casting `lam : Fin n → ℕ` to `ℤ` yields a snake iff `lam` is a nonnegative snake. -/
theorem isSnake_natCast_iff {lam : Fin n → ℕ} :
    IsSnake (fun i ↦ (lam i : ℤ)) ↔ IsNonnegSnake lam :=
  ⟨fun h _ _ hij ↦ Int.ofNat_le.mp (h hij), fun h _ _ hij ↦ Int.ofNat_le.mpr (h hij)⟩

/-- A snake with all entries nonnegative comes from a unique nonnegative snake `Fin n → ℕ`. -/
theorem exists_isNonnegSnake_of_isSnake {lam : Fin n → ℤ} (hlam : IsSnake lam)
    (hnn : ∀ i : Fin n, 0 ≤ lam i) :
    ∃ μ : Fin n → ℕ, IsNonnegSnake μ ∧ lam = fun i ↦ (μ i : ℤ) := by
  refine ⟨fun i ↦ (lam i).toNat, fun i j hij ↦ ?_,
    funext fun i ↦ (Int.toNat_of_nonneg (hnn i)).symm⟩
  have hle : lam j ≤ lam i := hlam hij
  have hni : ((lam i).toNat : ℤ) = lam i := Int.toNat_of_nonneg (hnn i)
  have hnj : ((lam j).toNat : ℤ) = lam j := Int.toNat_of_nonneg (hnn j)
  dsimp only
  omega

/-- Adding a constant `d : ℤ` to every entry of `lam : Fin n → ℤ` (`def.snakes` (c)). -/
def snakeAddConst (lam : Fin n → ℤ) (d : ℤ) : Fin n → ℤ :=
  fun i ↦ lam i + d

/-- Unfolding lemma for `snakeAddConst`. -/
theorem snakeAddConst_def (lam : Fin n → ℤ) (d : ℤ) :
    snakeAddConst lam d = fun i ↦ lam i + d :=
  rfl

/-- Pointwise evaluation of `snakeAddConst`. -/
@[simp, grind =]
theorem snakeAddConst_apply (lam : Fin n → ℤ) (d : ℤ) (i : Fin n) :
    snakeAddConst lam d i = lam i + d :=
  rfl

/-- Subtracting a constant `d : ℤ` from every entry of `lam : Fin n → ℤ` (`def.snakes` (c)). -/
def snakeSubConst (lam : Fin n → ℤ) (d : ℤ) : Fin n → ℤ :=
  fun i ↦ lam i - d

/-- Unfolding lemma for `snakeSubConst`. -/
theorem snakeSubConst_def (lam : Fin n → ℤ) (d : ℤ) :
    snakeSubConst lam d = fun i ↦ lam i - d :=
  rfl

/-- Pointwise evaluation of `snakeSubConst`. -/
@[simp, grind =]
theorem snakeSubConst_apply (lam : Fin n → ℤ) (d : ℤ) (i : Fin n) :
    snakeSubConst lam d i = lam i - d :=
  rfl

/-- Subtracting `d` equals adding `-d`. -/
theorem snakeSubConst_eq_snakeAddConst_neg (lam : Fin n → ℤ) (d : ℤ) :
    snakeSubConst lam d = snakeAddConst lam (-d) := by
  ext i
  simp [sub_eq_add_neg]

/-- The dual snake `lam^∨ = (-lam_{n-1}, ..., -lam_0)` (`def.snakes` (d)). -/
def snakeDual (lam : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ -lam (Fin.rev i)

/-- Unfolding lemma for `snakeDual`. -/
theorem snakeDual_def (lam : Fin n → ℤ) :
    snakeDual lam = fun i ↦ -lam (Fin.rev i) :=
  rfl

/-- Pointwise evaluation of `snakeDual`. -/
@[simp, grind =]
theorem snakeDual_apply (lam : Fin n → ℤ) (i : Fin n) :
    snakeDual lam i = -lam (Fin.rev i) :=
  rfl

/-- `snakeDual` is an involution on `Fin n → ℤ`. -/
@[simp, grind =]
theorem snakeDual_snakeDual (lam : Fin n → ℤ) :
    snakeDual (snakeDual lam) = lam := by
  ext i
  simp

/-- The staircase snake `ρ = (n - 1, n - 2, ..., 1, 0)` (`def.snakes` (f)). -/
def snakeRho (n : ℕ) : Fin n → ℤ :=
  fun i ↦ ((n - 1 - (i : ℕ) : ℕ) : ℤ)

/-- Unfolding lemma for `snakeRho`. -/
theorem snakeRho_def (n : ℕ) :
    snakeRho n = fun i : Fin n ↦ ((n - 1 - (i : ℕ) : ℕ) : ℤ) :=
  rfl

/-- Pointwise evaluation of `snakeRho` (`eq.snakes.f.rhoi=`). -/
@[simp, grind =]
theorem snakeRho_apply (n : ℕ) (i : Fin n) :
    snakeRho n i = (n : ℤ) - 1 - (i : ℤ) := by
  have hi := i.isLt
  rw [snakeRho_def]
  dsimp only
  omega

/-- `snakeRho n` is a snake. -/
theorem snakeRho_isSnake (n : ℕ) : IsSnake (snakeRho n) := by
  intro i j hij
  simp only [snakeRho_apply]
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
  omega

/-- Every entry of `snakeRho n` is nonnegative. -/
theorem snakeRho_nonneg (n : ℕ) (i : Fin n) : 0 ≤ snakeRho n i := by
  have hi := i.isLt
  simp only [snakeRho_apply]
  omega

/-- `lam + snakeRho n` coincides with `TauCeti.schurBeta lam`. -/
theorem add_snakeRho_eq_schurBeta (lam : Fin n → ℤ) :
    lam + snakeRho n = TauCeti.schurBeta lam := by
  ext i
  have hi := i.isLt
  rw [Pi.add_apply, snakeRho_apply, TauCeti.schurBeta_apply]
  omega

/-- Shifting a snake by `+ d` preserves `IsSnake` (`prop.snakes.trivia` (a)). -/
theorem IsSnake.add_const {lam : Fin n → ℤ} (hlam : IsSnake lam) (d : ℤ) :
    IsSnake (snakeAddConst lam d) :=
  fun _ _ hij ↦ Int.add_le_add_right (hlam hij) d

/-- Shifting a snake by `- d` preserves `IsSnake` (`prop.snakes.trivia` (a)). -/
theorem IsSnake.sub_const {lam : Fin n → ℤ} (hlam : IsSnake lam) (d : ℤ) :
    IsSnake (snakeSubConst lam d) :=
  fun _ _ hij ↦ sub_le_sub_right (hlam hij) d

/-- The dual `snakeDual lam` of a snake is a snake (`prop.snakes.trivia` (b)). -/
theorem IsSnake.dual {lam : Fin n → ℤ} (hlam : IsSnake lam) :
    IsSnake (snakeDual lam) :=
  fun _ _ hij ↦ neg_le_neg (hlam (Fin.rev_le_rev.mpr hij))

/-- `(lam + μ) +_c d = (lam +_c d) + μ` (`prop.snakes.trivia` (c)). -/
theorem snakeAddConst_add (lam μ : Fin n → ℤ) (d : ℤ) :
    snakeAddConst (lam + μ) d = snakeAddConst lam d + μ := by
  ext i
  simp only [snakeAddConst_apply, Pi.add_apply]
  ring

/-- `lam +_c (d + e) = (lam +_c d) +_c e` (`prop.snakes.trivia` (d)). -/
theorem snakeAddConst_add_const (lam : Fin n → ℤ) (d e : ℤ) :
    snakeAddConst lam (d + e) = snakeAddConst (snakeAddConst lam d) e := by
  ext i
  simp only [snakeAddConst_apply]
  ring

/-- `(lam +_c d) -_c d = lam` (`prop.snakes.trivia` (e)). -/
@[simp, grind =]
theorem snakeSubConst_snakeAddConst (lam : Fin n → ℤ) (d : ℤ) :
    snakeSubConst (snakeAddConst lam d) d = lam := by
  ext i
  simp

/-- `(lam -_c d) +_c d = lam` (`prop.snakes.trivia` (e)). -/
@[simp, grind =]
theorem snakeAddConst_snakeSubConst (lam : Fin n → ℤ) (d : ℤ) :
    snakeAddConst (snakeSubConst lam d) d = lam := by
  ext i
  simp

/-- Shifting by `0` leaves `lam` unchanged. -/
@[simp, grind =]
theorem snakeAddConst_zero (lam : Fin n → ℤ) :
    snakeAddConst lam 0 = lam := by
  ext i
  simp

/-- Subtracting `0` leaves `lam` unchanged. -/
@[simp, grind =]
theorem snakeSubConst_zero (lam : Fin n → ℤ) :
    snakeSubConst lam 0 = lam := by
  ext i
  simp

end Snakes

section Alternants

section

variable {n : ℕ} {R : Type*} [CommRing R]

variable (n R) in
/-- The **Laurent alternant** `a_λ = ∑_{w ∈ S_n} (-1)^w ∏_i x_{w(i)}^{λ_i}` (`def.alt`),
implemented via `TauCeti.antisymmetrizer`. -/
noncomputable def alternantLaurent (lam : Fin n → ℤ) : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  TauCeti.antisymmetrizer (∏ i : Fin n, TauCeti.laurentVar (R := R) i (lam i))

variable (n R) in
/-- Unfolding lemma for `alternantLaurent`. -/
theorem alternantLaurent_def (lam : Fin n → ℤ) :
    alternantLaurent n R lam =
      TauCeti.antisymmetrizer (∏ i : Fin n, TauCeti.laurentVar (R := R) i (lam i)) :=
  rfl

/-- Explicit permutation sum formula for `alternantLaurent` (`def.alt`). -/
theorem alternantLaurent_eq_sum (lam : Fin n → ℤ) :
    alternantLaurent n R lam =
      ∑ w : Equiv.Perm (Fin n),
        Equiv.Perm.sign w • ∏ i : Fin n, TauCeti.laurentVar (R := R) (w i) (lam i) := by
  rw [alternantLaurent_def, TauCeti.antisymmetrizer_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ TauCeti.renameLaurent_laurentVar w i (lam i)

/-- Column-indexed determinantal identity `a_λ = det (x_i ^ λ_j)` (`prop.alt`). -/
theorem alternantLaurent_eq_det_col (lam : Fin n → ℤ) :
    alternantLaurent n R lam =
      (Matrix.of fun i j : Fin n ↦ TauCeti.laurentVar (R := R) i (lam j)).det := by
  rw [alternantLaurent_eq_sum, Matrix.det_apply]
  simp only [Matrix.of_apply]

/-- Row-indexed determinantal identity `a_λ = det (x_j ^ λ_i)` (`prop.alt`). -/
theorem alternantLaurent_eq_det_row (lam : Fin n → ℤ) :
    alternantLaurent n R lam =
      (Matrix.of fun i j : Fin n ↦ TauCeti.laurentVar (R := R) j (lam i)).det := by
  rw [alternantLaurent_eq_det_col, ← Matrix.det_transpose]
  rfl

private theorem isRegular_laurentVar_sub_laurentVar {i j : Fin n} (hij : i ≠ j) :
    IsRegular (TauCeti.laurentVar (R := R) i 1 - TauCeti.laurentVar j 1) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro f g hfg
  dsimp only at hfg
  have hmul : (TauCeti.laurentVar (R := R) i 1 - TauCeti.laurentVar j 1) * (f - g) = 0 := by
    rw [mul_sub, hfg, sub_self]
  suffices hzero : f - g = 0 from sub_eq_zero.mp hzero
  by_contra hne
  have hsupp : (f - g).coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun hc ↦ hne (AddMonoidAlgebra.coeff_inj.mp (by simpa using hc))
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ :=
    Finset.exists_min_image (f - g).coeff.support (fun d : Fin n →₀ ℤ ↦ d i) hsupp
  let e : Fin n →₀ ℤ := d₀ + Finsupp.single j 1
  have hc0 :
      ((TauCeti.laurentVar (R := R) i 1 - TauCeti.laurentVar j 1) * (f - g)).coeff e = 0 := by
    rw [hmul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, TauCeti.laurentVar_def,
    TauCeti.laurentVar_def, AddMonoidAlgebra.coeff_single_mul_apply,
    AddMonoidAlgebra.coeff_single_mul_apply] at hc0
  have hd_left : -(Finsupp.single i (1 : ℤ)) + e ∉ (f - g).coeff.support := by
    intro hmem
    have hle := hd₀_min _ hmem
    simp only [e, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply, hij.symm,
      ↓reduceIte, add_zero] at hle
    omega
  have h_left_zero : (f - g).coeff (-(Finsupp.single i (1 : ℤ)) + e) = 0 :=
    Finsupp.notMem_support_iff.mp hd_left
  have h_right_eq : -(Finsupp.single j (1 : ℤ)) + e = d₀ := by
    ext k
    simp [e]
  rw [h_left_zero, h_right_eq, one_mul, one_mul, zero_sub, neg_eq_zero] at hc0
  exact Finsupp.mem_support_iff.mp hd₀_mem hc0

/-- Shifting exponents by `+ d` multiplies `alternantLaurent` by `x_Π ^ d` (`lem.alt.move`). -/
theorem alternantLaurent_add_const (lam : Fin n → ℤ) (d : ℤ) :
    alternantLaurent n R (snakeAddConst lam d) =
      xProdZPow n R d * alternantLaurent n R lam := by
  rw [alternantLaurent_eq_sum, alternantLaurent_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_smul_comm]
  congr 1
  have hprod : (∏ i : Fin n, TauCeti.laurentVar (R := R) (w i) (snakeAddConst lam d i)) =
      (∏ i : Fin n, TauCeti.laurentVar (R := R) (w i) (lam i)) *
        ∏ i : Fin n, TauCeti.laurentVar (R := R) (w i) d := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [snakeAddConst_apply, TauCeti.laurentVar_add]
  have hperm : (∏ i : Fin n, TauCeti.laurentVar (R := R) (w i) d) = xProdZPow n R d := by
    rw [xProdZPow_def]
    exact Equiv.prod_comp w fun j ↦ TauCeti.laurentVar (R := R) j d
  rw [hprod, hperm, mul_comm]

end

section

variable (n : ℕ) (R : Type*) [CommRing R]

/-- Vandermonde factorization `a_ρ = ∏_{i < j} (x_i - x_j)` (`prop.alt`). -/
theorem alternantLaurent_rho_eq_prod_sub :
    alternantLaurent n R (snakeRho n) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (TauCeti.laurentVar (R := R) i 1 - TauCeti.laurentVar j 1) := by
  have hvan := TauCeti.schurLaurent_mul_vandermonde (R := R) (0 : Fin n → ℤ)
  have hlam : (0 : Fin n → ℤ) = fun i : Fin n ↦ ((⊥ : YoungDiagram).rowLen i : ℤ) := by
    ext i
    simp [YoungDiagram.rowLen_bot]
  have hcol : (⊥ : YoungDiagram).colLen 0 ≤ n := by
    simp [YoungDiagram.colLen_bot]
  have h0 : TauCeti.schurLaurent n R (0 : Fin n → ℤ) = 1 := by
    rw [hlam, TauCeti.schurLaurent_of_youngDiagram ⊥ hcol, TauCeti.diagramSchurPoly_bot, map_one]
  have hβ : TauCeti.schurBeta (0 : Fin n → ℤ) = snakeRho n := by
    rw [← add_snakeRho_eq_schurBeta, zero_add]
  rw [h0, one_mul, hβ] at hvan
  exact hvan.symm

/-- The staircase alternant `a_ρ` is a regular element of `AddMonoidAlgebra R (Fin n →₀ ℤ)` over
any commutative ring `R` (`lem.alt.rho-reg`). -/
theorem isRegular_alternantLaurent_rho :
    IsRegular (alternantLaurent n R (snakeRho n)) := by
  rw [alternantLaurent_rho_eq_prod_sub]
  refine Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) isRegular_one fun i _ ↦ ?_
  refine Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) isRegular_one fun j hj ↦ ?_
  exact isRegular_laurentVar_sub_laurentVar (ne_of_lt (Finset.mem_Ioi.mp hj))

end

section

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Divisibility of `a_{λ + ρ}` by `a_ρ` in `AddMonoidAlgebra R (Fin n →₀ ℤ)` for every snake `λ`
(`lem.alt.L`), proved via Grinberg's right-shift strategy. -/
theorem exists_mul_alternantLaurent_rho {lam : Fin n → ℤ} (hlam : IsSnake lam) :
    ∃ u : AddMonoidAlgebra R (Fin n →₀ ℤ),
      alternantLaurent n R (lam + snakeRho n) = alternantLaurent n R (snakeRho n) * u := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, ?_⟩
    rw [mul_one]
    congr 1
    exact Subsingleton.elim _ _
  · let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩
    let d : ℤ := -lam last
    have hnn : ∀ i : Fin n, 0 ≤ snakeAddConst lam d i := fun i ↦ by
      have hi : i ≤ last := Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt)
      have hle := hlam hi
      simp only [snakeAddConst_apply, d]
      omega
    obtain ⟨μ, hμ, hμeq⟩ := exists_isNonnegSnake_of_isSnake (hlam.add_const d) hnn
    let μD := YoungDiagram.ofRowLensFin μ hμ
    let sμ := TauCeti.toLaurentAlgHom (R := R) (n := n) (TauCeti.diagramSchurPoly n R μD)
    have hs_eq : TauCeti.schurLaurent n R (snakeAddConst lam d) = sμ := by
      have hrow : snakeAddConst lam d = fun i : Fin n ↦ (μD.rowLen i : ℤ) := by
        rw [hμeq]
        ext i
        exact congrArg Nat.cast (YoungDiagram.rowLen_ofRowLensFin μ hμ i).symm
      rw [hrow]
      exact TauCeti.schurLaurent_of_youngDiagram μD (YoungDiagram.colLen_zero_ofRowLensFin_le μ hμ)
    have hvan := TauCeti.schurLaurent_mul_vandermonde (R := R) (snakeAddConst lam d)
    rw [hs_eq, mul_comm, ← alternantLaurent_rho_eq_prod_sub, ← add_snakeRho_eq_schurBeta,
      ← snakeAddConst_add, ← alternantLaurent_def, alternantLaurent_add_const] at hvan
    refine ⟨xProdZPow n R (-d) * sμ, ?_⟩
    calc
      alternantLaurent n R (lam + snakeRho n)
          = 1 * alternantLaurent n R (lam + snakeRho n) := (one_mul _).symm
      _ = xProdZPow n R (-d) * (xProdZPow n R d * alternantLaurent n R (lam + snakeRho n)) := by
            rw [← mul_assoc, xProdZPow_neg_mul_self]
      _ = xProdZPow n R (-d) * (alternantLaurent n R (snakeRho n) * sμ) := by rw [← hvan]
      _ = alternantLaurent n R (snakeRho n) * (xProdZPow n R (-d) * sμ) := mul_left_comm _ _ _

end

end Alternants

section SchurLaurentBar

variable {n : ℕ} {R : Type*} [CommRing R]

variable (n R) in
/-- **Extended Schur Laurent polynomial** `s̄_λ` in `AddMonoidAlgebra R (Fin n →₀ ℤ)`
(`def.alt.sbar`), alias for `TauCeti.schurLaurent n R lam`. -/
noncomputable def schurLaurentBar (lam : Fin n → ℤ) : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  TauCeti.schurLaurent n R lam

variable (n R) in
/-- Unfolding lemma for `schurLaurentBar`. -/
theorem schurLaurentBar_def (lam : Fin n → ℤ) :
    schurLaurentBar n R lam = TauCeti.schurLaurent n R lam :=
  rfl

/-- Bialternant defining relation `a_ρ * s̄_λ = a_{λ + ρ}` (`def.alt.sbar`). -/
theorem alternantLaurent_rho_mul_schurLaurentBar (lam : Fin n → ℤ) :
    alternantLaurent n R (snakeRho n) * schurLaurentBar n R lam =
      alternantLaurent n R (lam + snakeRho n) := by
  rw [alternantLaurent_rho_eq_prod_sub, schurLaurentBar_def, mul_comm,
    TauCeti.schurLaurent_mul_vandermonde, ← add_snakeRho_eq_schurBeta, alternantLaurent_def]

/-- Uniqueness of the quotient `a_{λ + ρ} / a_ρ = s̄_λ` by regularity of `a_ρ`
(`def.alt.sbar`). -/
theorem eq_schurLaurentBar_of_mul_eq {lam : Fin n → ℤ} {u : AddMonoidAlgebra R (Fin n →₀ ℤ)}
    (hu : alternantLaurent n R (snakeRho n) * u = alternantLaurent n R (lam + snakeRho n)) :
    u = schurLaurentBar n R lam :=
  (isRegular_alternantLaurent_rho n R).left
    (hu.trans (alternantLaurent_rho_mul_schurLaurentBar lam).symm)

/-- Agreement of `schurLaurentBar` on a Young diagram `μ` with at most `n` rows with
`TauCeti.diagramSchurPoly` (`lem.alt.sbar`). -/
theorem schurLaurentBar_of_youngDiagram (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    schurLaurentBar n R (fun i : Fin n ↦ (μ.rowLen i : ℤ)) =
      TauCeti.toLaurentAlgHom (TauCeti.diagramSchurPoly n R μ) :=
  TauCeti.schurLaurent_of_youngDiagram μ hμ

/-- Agreement of `schurLaurentBar` on a nonnegative snake `lam : Fin n → ℕ` with the polynomial
Schur function of `YoungDiagram.ofRowLensFin lam hlam` (`lem.alt.sbar`). -/
theorem schurLaurentBar_of_nonneg {lam : Fin n → ℕ} (hlam : IsNonnegSnake lam) :
    schurLaurentBar n R (fun i ↦ (lam i : ℤ)) =
      TauCeti.toLaurentAlgHom
        (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin lam hlam)) := by
  have hrow : (fun i : Fin n ↦ (lam i : ℤ)) =
      fun i : Fin n ↦ ((YoungDiagram.ofRowLensFin lam hlam).rowLen i : ℤ) := by
    ext i
    exact congrArg Nat.cast (YoungDiagram.rowLen_ofRowLensFin lam hlam i).symm
  rw [hrow]
  exact schurLaurentBar_of_youngDiagram (YoungDiagram.ofRowLensFin lam hlam)
    (YoungDiagram.colLen_zero_ofRowLensFin_le lam hlam)

/-- Shift equivariance `s̄_{λ + d} = x_Π ^ d * s̄_λ` (`lem.alt.smove`). -/
theorem schurLaurentBar_add_const (lam : Fin n → ℤ) (d : ℤ) :
    schurLaurentBar n R (snakeAddConst lam d) = xProdZPow n R d * schurLaurentBar n R lam := by
  rw [schurLaurentBar_def, snakeAddConst_def, TauCeti.schurLaurent_add_const, xProdZPow_def,
    schurLaurentBar_def]

/-- **Littlewood–Richardson rule for bounded Young diagrams** (`lem.alt.lrr`). -/
theorem schurLaurentBar_mul_schurLaurentBar_youngDiagram {μD νD : YoungDiagram}
    (hμ : μD.colLen 0 ≤ n) (hν : νD.colLen 0 ≤ n) :
    schurLaurentBar n R (fun i : Fin n ↦ (μD.rowLen i : ℤ)) *
        schurLaurentBar n R (fun i : Fin n ↦ (νD.rowLen i : ℤ)) =
      ∑ lam : (μD.card + νD.card).Partition with
          (YoungDiagram.ofPartition lam).colLen 0 ≤ n,
        Nat.card (TauCeti.LRTableau μD (YoungDiagram.ofPartition lam) νD) •
          schurLaurentBar n R (fun i : Fin n ↦ ((YoungDiagram.ofPartition lam).rowLen i : ℤ)) := by
  classical
  have hlr := congrArg (TauCeti.toLaurentAlgHom (R := R) (n := n))
    (TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau (R := R) (N := n) μD νD)
  rw [map_mul, map_sum, ← schurLaurentBar_of_youngDiagram μD hμ,
    ← schurLaurentBar_of_youngDiagram νD hν] at hlr
  rw [hlr]
  simp_rw [map_nsmul]
  rw [← Finset.sum_filter_of_ne (p := fun lam : (μD.card + νD.card).Partition ↦
    (YoungDiagram.ofPartition lam).colLen 0 ≤ n) fun lam _ hcol ↦ by
      by_contra hlt
      exact hcol (by
        rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hlt), map_zero, smul_zero])]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  rw [schurLaurentBar_of_youngDiagram (YoungDiagram.ofPartition lam) (Finset.mem_filter.mp hlam).2]

/-- **Littlewood–Richardson rule for nonnegative snakes** (`lem.alt.lrr`). -/
theorem schurLaurentBar_mul_schurLaurentBar_nonneg {μ ν : Fin n → ℕ}
    (hμ : IsNonnegSnake μ) (hν : IsNonnegSnake ν) :
    schurLaurentBar n R (fun i ↦ (μ i : ℤ)) * schurLaurentBar n R (fun i ↦ (ν i : ℤ)) =
      ∑ lam : ((YoungDiagram.ofRowLensFin μ hμ).card +
          (YoungDiagram.ofRowLensFin ν hν).card).Partition with
          (YoungDiagram.ofPartition lam).colLen 0 ≤ n,
        Nat.card (TauCeti.LRTableau (YoungDiagram.ofRowLensFin μ hμ)
          (YoungDiagram.ofPartition lam) (YoungDiagram.ofRowLensFin ν hν)) •
          schurLaurentBar n R
            (fun i : Fin n ↦ ((YoungDiagram.ofPartition lam).rowLen i : ℤ)) := by
  have hμ_row : (fun i : Fin n ↦ (μ i : ℤ)) =
      fun i : Fin n ↦ ((YoungDiagram.ofRowLensFin μ hμ).rowLen i : ℤ) := by
    ext i
    exact congrArg Nat.cast (YoungDiagram.rowLen_ofRowLensFin μ hμ i).symm
  have hν_row : (fun i : Fin n ↦ (ν i : ℤ)) =
      fun i : Fin n ↦ ((YoungDiagram.ofRowLensFin ν hν).rowLen i : ℤ) := by
    ext i
    exact congrArg Nat.cast (YoungDiagram.rowLen_ofRowLensFin ν hν i).symm
  rw [hμ_row, hν_row]
  exact schurLaurentBar_mul_schurLaurentBar_youngDiagram
    (YoungDiagram.colLen_zero_ofRowLensFin_le μ hμ)
    (YoungDiagram.colLen_zero_ofRowLensFin_le ν hν)

/-- The `Fin n → ℤ` row-length vector of `YoungDiagram.ofPartition lam` is a snake. -/
theorem isSnake_rowLen_ofPartition (m : ℕ) (lam : m.Partition) :
    IsSnake (fun i : Fin n ↦ ((YoungDiagram.ofPartition lam).rowLen i : ℤ)) :=
  fun _ _ hij ↦ Int.ofNat_le.mpr ((YoungDiagram.ofPartition lam).rowLen_anti _ _ hij)

/-- The map sending a partition `lam : m.Partition` with at most `n` rows to its `Fin n → ℤ`
row-length vector is injective on `{lam | (YoungDiagram.ofPartition lam).colLen 0 ≤ n}`. -/
theorem injOn_rowLen_ofPartition (m : ℕ) :
    Set.InjOn
      (fun lam : m.Partition ↦ fun i : Fin n ↦ ((YoungDiagram.ofPartition lam).rowLen i : ℤ))
      {lam | (YoungDiagram.ofPartition lam).colLen 0 ≤ n} := by
  intro lam₁ h₁ lam₂ h₂ heq
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < n
  · exact Int.ofNat.inj (congrFun heq ⟨i, hi⟩)
  · have hcol1 : (YoungDiagram.ofPartition lam₁).colLen 0 ≤ i :=
      le_trans h₁ (not_lt.mp hi)
    have hcol2 : (YoungDiagram.ofPartition lam₂).colLen 0 ≤ i :=
      le_trans h₂ (not_lt.mp hi)
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hcol1,
      YoungDiagram.rowLen_eq_zero_of_colLen_le hcol2]

/-- **Linear independence of extended Schur Laurent polynomials** over `R` (`lem.alt.linind`). -/
theorem linearIndependent_schurLaurentBar :
    LinearIndependent R fun lam : {lam : Fin n → ℤ // IsSnake lam} ↦
      schurLaurentBar n R lam.1 :=
  linearIndependent_schurLaurent

/-- **Contragredient duality** `s̄_{λ^∨} = s̄_λ(x_1⁻¹, ..., x_n⁻¹)` (`lem.alt.inverses`). -/
theorem invertLaurent_schurLaurentBar (lam : Fin n → ℤ) :
    TauCeti.invertLaurent (schurLaurentBar n R lam) = schurLaurentBar n R (snakeDual lam) :=
  invertLaurent_schurLaurent lam

end SchurLaurentBar

section CompleteAndPieri

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The single-row tuple `(k, 0, ..., 0) : Fin n → ℕ` is a nonnegative snake. -/
theorem isNonnegSnake_single (k : ℕ) :
    IsNonnegSnake (fun i : Fin n ↦ if (i : ℕ) = 0 then k else 0) := by
  intro i j hij
  dsimp only
  split_ifs with hj hi
  · exact le_rfl
  · exfalso; apply hi; have := Fin.le_def.mp hij; omega
  · exact Nat.zero_le _
  · exact le_rfl

/-- For `k : ℕ` and `[NeZero n]`, `s̄_{(k)} = h_k^+` (`lem.alt.h`). -/
theorem schurLaurentBar_single_nat [NeZero n] (k : ℕ) :
    schurLaurentBar n R (fun i : Fin n ↦ if (i : ℕ) = 0 then (k : ℤ) else 0) =
      hPlusLaurent n R k :=
  (hPlusLaurent_eq_schurLaurent_single (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) k).symm

/-- The **size** `|λ| = ∑ i, λ_i` of an integer tuple `lam : Fin n → ℤ` (`def.size-snake`). -/
def snakeSize (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, lam i

/-- Unfolding lemma for `snakeSize`. -/
theorem snakeSize_def (lam : Fin n → ℤ) :
    snakeSize lam = ∑ i : Fin n, lam i :=
  rfl

/-- `|λ + μ| = |λ| + |μ|` (`prop.size-snake.easies` (a)). -/
theorem snakeSize_add (lam μ : Fin n → ℤ) :
    snakeSize (lam + μ) = snakeSize lam + snakeSize μ := by
  simp only [snakeSize_def, Pi.add_apply, Finset.sum_add_distrib]

/-- `|λ +_c d| = |λ| + n * d` (`prop.size-snake.easies` (b)). -/
theorem snakeSize_addConst (lam : Fin n → ℤ) (d : ℤ) :
    snakeSize (snakeAddConst lam d) = snakeSize lam + (n : ℤ) * d := by
  simp only [snakeSize_def, snakeAddConst_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `|λ -_c d| = |λ| - n * d` (`prop.size-snake.easies` (b)). -/
theorem snakeSize_subConst (lam : Fin n → ℤ) (d : ℤ) :
    snakeSize (snakeSubConst lam d) = snakeSize lam - (n : ℤ) * d := by
  simp only [snakeSize_def, snakeSubConst_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `|λ^∨| = -|λ|` (`prop.size-snake.easies` (c)). -/
@[simp, grind =]
theorem snakeSize_dual (lam : Fin n → ℤ) :
    snakeSize (snakeDual lam) = -snakeSize lam := by
  simp only [snakeSize_def, snakeDual_apply, Finset.sum_neg_distrib]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- If `μ ⇀ λ` (`ExtendedSchur.SnakeInterlaces μ lam`), then both `μ` and `λ` are snakes
(`prop.horstr.easies` (a)). -/
theorem snakeInterlaces_imp_isSnake {μ lam : Fin n → ℤ} (h : SnakeInterlaces μ lam) :
    IsSnake μ ∧ IsSnake lam :=
  ⟨h.antitone_left, h.antitone_right⟩

/-- `λ^∨ ⇀ μ^∨ ↔ μ ⇀ λ` (`prop.horstr.easies` (b)). -/
theorem snakeInterlaces_dual_iff (lam μ : Fin n → ℤ) :
    SnakeInterlaces (snakeDual lam) (snakeDual μ) ↔ SnakeInterlaces μ lam :=
  snakeInterlaces_rev_neg_iff μ lam

/-- `μ +_c d ⇀ λ +_c d ↔ μ ⇀ λ` (`prop.horstr.easies` (c)). -/
theorem snakeInterlaces_addConst_iff (μ lam : Fin n → ℤ) (d : ℤ) :
    SnakeInterlaces (snakeAddConst μ d) (snakeAddConst lam d) ↔
      SnakeInterlaces μ lam :=
  snakeInterlaces_add_const_iff μ lam d

/-- Membership in `ExtendedSchur.pieriPlusFinset lam k` characterized via `IsSnake`,
`ExtendedSchur.SnakeInterlaces`, and `snakeSize`. -/
theorem mem_pieriPlusFinset_iff_snakeSize {lam μ : Fin n → ℤ} {k : ℤ} :
    μ ∈ pieriPlusFinset lam k ↔
      IsSnake μ ∧ SnakeInterlaces μ lam ∧ snakeSize μ - snakeSize lam = k := by
  rw [mem_pieriPlusFinset, snakeSize_def, snakeSize_def]
  exact ⟨fun ⟨hs, hsum⟩ ↦ ⟨hs.antitone_left, hs, by omega⟩, fun ⟨_, hs, hsum⟩ ↦ ⟨hs, by omega⟩⟩

/-- Membership in `ExtendedSchur.pieriMinusFinset lam k` characterized via `IsSnake`,
`ExtendedSchur.SnakeInterlaces`, and `snakeSize`. -/
theorem mem_pieriMinusFinset_iff_snakeSize {lam μ : Fin n → ℤ} {k : ℤ} :
    μ ∈ pieriMinusFinset lam k ↔
      IsSnake μ ∧ SnakeInterlaces lam μ ∧ snakeSize lam - snakeSize μ = k := by
  rw [mem_pieriMinusFinset, snakeSize_def, snakeSize_def]
  exact ⟨fun ⟨hs, hsum⟩ ↦ ⟨hs.antitone_right, hs, by omega⟩, fun ⟨_, hs, hsum⟩ ↦ ⟨hs, by omega⟩⟩

/-- **Extended `+`-Pieri rule** (`prop.alt.pieri1`): for any snake `λ` and any `k : ℤ`,
`h_k^+ * s̄_λ = ∑_{μ ⇀ λ, |μ| - |λ| = k} s̄_μ`. -/
theorem hPlusLaurent_mul_schurLaurentBar {lam : Fin n → ℤ} (hlam : IsSnake lam) (k : ℤ) :
    hPlusLaurent n R k * schurLaurentBar n R lam =
      ∑ μ ∈ pieriPlusFinset lam k, schurLaurentBar n R μ :=
  hPlusLaurent_mul_schurLaurent hlam k

/-- **Extended `-`-Pieri rule** (`prop.alt.pieri2`): for any snake `λ` and any `k : ℤ`,
`h_k^- * s̄_λ = ∑_{λ ⇀ μ, |λ| - |μ| = k} s̄_μ`. -/
theorem hMinusLaurent_mul_schurLaurentBar {lam : Fin n → ℤ} (hlam : IsSnake lam) (k : ℤ) :
    hMinusLaurent n R k * schurLaurentBar n R lam =
      ∑ μ ∈ pieriMinusFinset lam k, schurLaurentBar n R μ :=
  hMinusLaurent_mul_schurLaurent hlam k

end CompleteAndPieri

section Witnesses

variable {R : Type*} [CommRing R]

private theorem isSnake_fin2 {a b : ℤ} (hab : b ≤ a) : IsSnake (![a, b] : Fin 2 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hab
  · exact absurd hij (by decide)
  · exact le_rfl

private theorem snakeInterlaces_fin2 {a b c d : ℤ} (h0 : c ≤ a) (h1 : d ≤ b) (h2 : b ≤ c) :
    SnakeInterlaces (![a, b] : Fin 2 → ℤ) (![c, d] : Fin 2 → ℤ) := by
  rw [snakeInterlaces_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i
    · exact h2
    · simp at hi

/-- Non-vacuity witness: on the mixed-sign snake `![1, -2]` in `2` variables over any nontrivial
commutative ring `R`, `IsSnake`, `alternantLaurent_rho_mul_schurLaurentBar`,
`schurLaurentBar_add_const`, and the explicit nonzero Pieri expansion of
`hPlusLaurent 2 R 1 * schurLaurentBar 2 R ![1, -2]` hold. -/
theorem exists_schurLaurentBar_pieri_witness [Nontrivial R] :
    IsSnake (![1, -2] : Fin 2 → ℤ) ∧
      alternantLaurent 2 R (snakeRho 2) * schurLaurentBar 2 R ![1, -2] =
        alternantLaurent 2 R (![1, -2] + snakeRho 2) ∧
      schurLaurentBar 2 R (snakeAddConst ![1, -2] 2) =
        xProdZPow 2 R 2 * schurLaurentBar 2 R ![1, -2] ∧
      hPlusLaurent 2 R 1 * schurLaurentBar 2 R ![1, -2] =
        schurLaurentBar 2 R ![2, -2] + schurLaurentBar 2 R ![1, -1] ∧
      hPlusLaurent 2 R 1 * schurLaurentBar 2 R ![1, -2] ≠ 0 := by
  have hsnake : IsSnake (![1, -2] : Fin 2 → ℤ) := isSnake_fin2 (by decide)
  have hset : pieriPlusFinset (![1, -2] : Fin 2 → ℤ) 1 = {![2, -2], ![1, -1]} := by
    ext μ
    simp only [mem_pieriPlusFinset, snakeInterlaces_iff, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsum⟩
      have h0 := h1 0
      have h1' := h1 1
      have h2' := h2 0 (by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1' h2'
      have hμ1 : μ 1 = -2 ∨ μ 1 = -1 := by omega
      rcases hμ1 with h | h
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; ext i; fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl)
      · exact ⟨snakeInterlaces_fin2 (by decide) (by decide) (by decide), by decide⟩
      · exact ⟨snakeInterlaces_fin2 (by decide) (by decide) (by decide), by decide⟩
  have hpieri : hPlusLaurent 2 R 1 * schurLaurentBar 2 R ![1, -2] =
      schurLaurentBar 2 R ![2, -2] + schurLaurentBar 2 R ![1, -1] := by
    rw [hPlusLaurent_mul_schurLaurentBar hsnake 1, hset, Finset.sum_pair (by decide)]
  have hne : hPlusLaurent 2 R 1 * schurLaurentBar 2 R ![1, -2] ≠ 0 := by
    rw [hpieri]
    intro h0
    let sa : {lam : Fin 2 → ℤ // IsSnake lam} := ⟨![2, -2], isSnake_fin2 (by decide)⟩
    let sb : {lam : Fin 2 → ℤ // IsSnake lam} := ⟨![1, -1], isSnake_fin2 (by decide)⟩
    have hsab : sa ≠ sb := fun h ↦ by
      have hval := congrArg (fun x : {lam : Fin 2 → ℤ // IsSnake lam} ↦ x.1 0) h
      simp [sa, sb] at hval
    have hli := (linearIndependent_iff'.mp (linearIndependent_schurLaurentBar (n := 2) (R := R)))
      ({sa, sb} : Finset _) (fun _ ↦ 1) (by
        rw [Finset.sum_pair hsab, one_smul, one_smul]
        exact h0) sa (Finset.mem_insert_self _ _)
    exact one_ne_zero hli
  exact ⟨hsnake, alternantLaurent_rho_mul_schurLaurentBar ![1, -2],
    schurLaurentBar_add_const ![1, -2] 2, hpieri, hne⟩

/-- Hypothesis-sharpness witness:
(1) `IsSnake` cannot be dropped from `hPlusLaurent_mul_schurLaurentBar` or
`hMinusLaurent_mul_schurLaurentBar` (`![0, 2]` fails both);
(2) `[NeZero n]` cannot be dropped from `schurLaurentBar_single_nat` (`n = 0`, `k = 1` fails). -/
theorem exists_laurentSchur_sharpness_witness [Nontrivial R] :
    (¬ IsSnake (![0, 2] : Fin 2 → ℤ) ∧
      hPlusLaurent 2 R 1 * schurLaurentBar 2 R ![0, 2] ≠
        ∑ μ ∈ pieriPlusFinset (![0, 2] : Fin 2 → ℤ) 1, schurLaurentBar 2 R μ ∧
      hMinusLaurent 2 R 1 * schurLaurentBar 2 R ![0, 2] ≠
        ∑ μ ∈ pieriMinusFinset (![0, 2] : Fin 2 → ℤ) 1, schurLaurentBar 2 R μ) ∧
      schurLaurentBar 0 R (fun i : Fin 0 ↦ if (i : ℕ) = 0 then (1 : ℤ) else 0) ≠
        hPlusLaurent 0 R 1 := by
  refine ⟨exists_pieri_antitone_sharpness_witness, ?_⟩
  have hL : schurLaurentBar 0 R (fun i : Fin 0 ↦ if (i : ℕ) = 0 then (1 : ℤ) else 0) = 1 := by
    have hlam : (fun i : Fin 0 ↦ if (i : ℕ) = 0 then (1 : ℤ) else 0) =
        fun i : Fin 0 ↦ ((⊥ : YoungDiagram).rowLen i : ℤ) := Subsingleton.elim _ _
    have hcol : (⊥ : YoungDiagram).colLen 0 ≤ 0 := by simp [YoungDiagram.colLen_bot]
    rw [hlam, schurLaurentBar_of_youngDiagram ⊥ hcol, TauCeti.diagramSchurPoly_bot, map_one]
  have hR : hPlusLaurent 0 R 1 = 0 := by
    rw [hPlusLaurent_of_nonneg (by decide), TauCeti.hsymmLaurent_def,
      show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, TauCeti.hsymmFinset_empty,
      ite_eq_right (by decide)]
  rw [hL, hR]
  exact one_ne_zero

end Witnesses

end Papers.arxiv_2008_06128.PelletierRessayre
