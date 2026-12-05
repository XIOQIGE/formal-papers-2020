module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Xiong, "A short proof of Spectral
   Sequences of Filtered Complexes", arXiv:2002.06394 (v1), https://arxiv.org/abs/2002.06394v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_06394.Butterfly
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Spectral Sequence of a Filtered Complex via the Butterfly Lemma

This module formalizes Section 3 (*The Construction*) of Rui Xiong, *A short proof of Spectral
Sequences of Filtered Complexes* (`arXiv:2002.06394v1`).

## Main declarations

- `FilteredChainComplex`: a `ℤ`-indexed chain complex of `R`-modules equipped with an
  increasing filtration `fil p n : Submodule R (complex.X n)` preserved by the differential.
- `FilteredChainComplex.filK`, `FilteredChainComplex.filI`: the preimage and image filtrations
  `d⁻¹(F_p C_{n-1})` and `d(F_p C_{n+1})`.
- `FilteredChainComplex.ZPage`, `FilteredChainComplex.BPage`, `FilteredChainComplex.EPage`:
  the `r`-th page cycle, boundary, and spectral-sequence terms `Z_{pq}^r`, `B_{pq}^r`, and
  `E_{pq}^r = Z_{pq}^r / B_{pq}^r`.
- `FilteredChainComplex.ZInfty`, `FilteredChainComplex.BInfty`, `FilteredChainComplex.EInfty`:
  the `E_∞` terms `Z_{pq}^∞ = ⨅ r, Z_{pq}^r`, `B_{pq}^∞ = ⨆ r, B_{pq}^r`, and
  `E_{pq}^∞ = Z_{pq}^∞ / B_{pq}^∞`.
- `FilteredChainComplex.zQuotEquivBQuot`: the Zassenhaus + Adjointness isomorphism
  `Z_{pq}^r / Z_{pq}^{r+1} ≃ₗ[R] B_{p-r, q+r-1}^{r+1} / B_{p-r, q+r-1}^r`.
- `FilteredChainComplex.dPage`, `FilteredChainComplex.dPageIn`: the outgoing and incoming
  `r`-th page differentials `d_{pq}^r : E_{pq}^r →ₗ[R] E_{p-r, q+r-1}^r` and
  `d_{p+r, q-r+1}^r : E_{p+r, q-r+1}^r →ₗ[R] E_{pq}^r`.
- `FilteredChainComplex.dPage_comp_dPage`, `FilteredChainComplex.ker_dPage`,
  `FilteredChainComplex.range_dPageIn`, `FilteredChainComplex.pageHomologyEquiv`: the identities
  `d^r ∘ d^r = 0`, `ker d^r = Z_{pq}^{r+1} / B_{pq}^r`, `im d^r = B_{pq}^{r+1} / B_{pq}^r`,
  and `ker d^r / im d^r ≃ₗ[R] E_{pq}^{r+1}`.

## Source correspondence

- Section 3:
  `FilteredChainComplex`, `ZPage`, `BPage`, `EPage`, `zQuotEquivBQuot`, `dPage`, `dPageIn`,
  `dPage_comp_dPage`, `ker_dPage`, `range_dPageIn`, `pageHomologyEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_06394

open CategoryTheory

universe u v

/-- A `ℤ`-indexed chain complex of `R`-modules equipped with an increasing filtration
compatible with the differential (Section 3). -/
structure FilteredChainComplex (R : Type u) [Ring R] where
  /-- The underlying `ℤ`-indexed chain complex of `R`-modules. -/
  complex : ChainComplex (ModuleCat.{v} R) ℤ
  /-- The increasing filtration `F_p C_n` in homological degree `n`. -/
  fil : ℤ → ∀ n : ℤ, Submodule R (complex.X n)
  /-- Monotonicity of the filtration in the filtration index `p`. -/
  mono : ∀ {p₁ p₂ : ℤ}, p₁ ≤ p₂ → ∀ n : ℤ, fil p₁ n ≤ fil p₂ n
  /-- Compatibility of the filtration with the differential `d : C_{n+1} → C_n`. -/
  diff_mem : ∀ (p n : ℤ), (fil p (n + 1)).map (complex.d (n + 1) n).hom ≤ fil p n

namespace FilteredChainComplex

variable {R : Type u} [Ring R] (C : FilteredChainComplex.{u, v} R)

/-- The differential `d_n : C_n →ₗ[R] C_{n-1}` as an `R`-linear map. -/
def d (n : ℤ) : C.complex.X n →ₗ[R] C.complex.X (n - 1) :=
  (C.complex.d n (n - 1)).hom

theorem d_def (n : ℤ) : C.d n = (C.complex.d n (n - 1)).hom := by
  simp only [d]

/-- The incoming differential `d_{n+1} : C_{n+1} →ₗ[R] C_n` as an `R`-linear map. -/
def dSucc (n : ℤ) : C.complex.X (n + 1) →ₗ[R] C.complex.X n :=
  (C.complex.d (n + 1) n).hom

theorem dSucc_def (n : ℤ) : C.dSucc n = (C.complex.d (n + 1) n).hom := by
  simp only [dSucc]

@[simp]
theorem d_comp_d (n : ℤ) : (C.d (n - 1)).comp (C.d n) = 0 := by
  ext x
  have h := ModuleCat.hom_ext_iff.mp (C.complex.d_comp_d n (n - 1) (n - 1 - 1))
  have h' := LinearMap.congr_fun h x
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply] at h'
  exact h'

@[simp]
theorem d_comp_dSucc (n : ℤ) : (C.d n).comp (C.dSucc n) = 0 := by
  ext x
  have h := ModuleCat.hom_ext_iff.mp (C.complex.d_comp_d (n + 1) n (n - 1))
  have h' := LinearMap.congr_fun h x
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply] at h'
  exact h'

@[simp]
theorem d_d_apply (n : ℤ) (x : C.complex.X n) : C.d (n - 1) (C.d n x) = 0 :=
  LinearMap.congr_fun (C.d_comp_d n) x

@[simp]
theorem d_dSucc_apply (n : ℤ) (x : C.complex.X (n + 1)) : C.d n (C.dSucc n x) = 0 :=
  LinearMap.congr_fun (C.d_comp_dSucc n) x

/-- `F_{-∞} C_n = ⋂_p F_p C_n`. -/
def filNegInfty (n : ℤ) : Submodule R (C.complex.X n) :=
  ⨅ p : ℤ, C.fil p n

theorem filNegInfty_def (n : ℤ) : C.filNegInfty n = ⨅ p : ℤ, C.fil p n := by
  simp only [filNegInfty]

/-- `F_{+∞} C_n = ⋃_p F_p C_n`. -/
def filPosInfty (n : ℤ) : Submodule R (C.complex.X n) :=
  ⨆ p : ℤ, C.fil p n

theorem filPosInfty_def (n : ℤ) : C.filPosInfty n = ⨆ p : ℤ, C.fil p n := by
  simp only [filPosInfty]

/-- `F_p K_n = d⁻¹(F_p C_{n-1})`. -/
def filK (p n : ℤ) : Submodule R (C.complex.X n) :=
  (C.fil p (n - 1)).comap (C.d n)

theorem filK_def (p n : ℤ) : C.filK p n = (C.fil p (n - 1)).comap (C.d n) := by
  simp only [filK]

/-- `F_{-∞} K_n = d⁻¹(F_{-∞} C_{n-1})`. -/
def filKNegInfty (n : ℤ) : Submodule R (C.complex.X n) :=
  (C.filNegInfty (n - 1)).comap (C.d n)

/-- `F_p I_n = d(F_p C_{n+1})`. -/
def filI (p n : ℤ) : Submodule R (C.complex.X n) :=
  (C.fil p (n + 1)).map (C.dSucc n)

theorem filI_def (p n : ℤ) : C.filI p n = (C.fil p (n + 1)).map (C.dSucc n) := by
  simp only [filI]

/-- `F_{+∞} I_n = d(F_{+∞} C_{n+1})`. -/
def filIPosInfty (n : ℤ) : Submodule R (C.complex.X n) :=
  (C.filPosInfty (n + 1)).map (C.dSucc n)

theorem filK_mono {p₁ p₂ : ℤ} (hp : p₁ ≤ p₂) (n : ℤ) : C.filK p₁ n ≤ C.filK p₂ n :=
  Submodule.comap_mono (C.mono hp (n - 1))

theorem filI_mono {p₁ p₂ : ℤ} (hp : p₁ ≤ p₂) (n : ℤ) : C.filI p₁ n ≤ C.filI p₂ n :=
  Submodule.map_mono (C.mono hp (n + 1))

theorem filI_le_fil (p n : ℤ) : C.filI p n ≤ C.fil p n :=
  C.diff_mem p n

private lemma map_XIsoOfEq_fil (p : ℤ) {n₁ n₂ : ℤ} (hn : n₁ = n₂) :
    (C.fil p n₁).map (C.complex.XIsoOfEq hn).hom.hom = C.fil p n₂ := by
  subst hn
  simp [Submodule.map_id]

private lemma map_XIsoOfEq_filI (p : ℤ) {n₁ n₂ : ℤ} (hn : n₁ = n₂) :
    (C.filI p n₁).map (C.complex.XIsoOfEq hn).hom.hom = C.filI p n₂ := by
  subst hn
  simp [Submodule.map_id]

private lemma map_XIsoOfEq_inf {n₁ n₂ : ℤ} (hn : n₁ = n₂)
    (P Q : Submodule R (C.complex.X n₁)) :
    (P ⊓ Q).map (C.complex.XIsoOfEq hn).hom.hom =
      P.map (C.complex.XIsoOfEq hn).hom.hom ⊓ Q.map (C.complex.XIsoOfEq hn).hom.hom := by
  subst hn
  simp [Submodule.map_id]

private lemma d_eq_dSucc_comp_XIsoOfEq (n : ℤ) :
    C.d n = (C.dSucc (n - 1)).comp (C.complex.XIsoOfEq (by omega : n = n - 1 + 1)).hom.hom := by
  have h := ModuleCat.hom_ext_iff.mp
    (C.complex.XIsoOfEq_hom_comp_d (by omega : n = n - 1 + 1) (n - 1))
  exact h.symm

theorem map_d_fil (p n : ℤ) : (C.fil p n).map (C.d n) = C.filI p (n - 1) := by
  rw [C.d_eq_dSucc_comp_XIsoOfEq n, Submodule.map_comp, C.map_XIsoOfEq_fil p (by omega)]
  rfl

theorem fil_le_filK (p n : ℤ) : C.fil p n ≤ C.filK p n := by
  rw [filK, ← Submodule.map_le_iff_le_comap, C.map_d_fil p n]
  exact C.filI_le_fil p (n - 1)

theorem filI_le_filK (m k n : ℤ) : C.filI m n ≤ C.filK k n := by
  intro y hy
  rcases Submodule.mem_map.mp hy with ⟨x, _, rfl⟩
  rw [filK, Submodule.mem_comap, C.d_dSucc_apply n x]
  exact zero_mem _

/-- The `r`-th page cycle submodule `Z_{pq}^r = F_{p-1} C_{p+q} + F_{p-r} K_{p+q} ∩ F_p C_{p+q}`. -/
def ZPage (r : ℕ) (p q : ℤ) : Submodule R (C.complex.X (p + q)) :=
  C.fil (p - 1) (p + q) ⊔ (C.filK (p - r) (p + q) ⊓ C.fil p (p + q))

theorem ZPage_def (r : ℕ) (p q : ℤ) :
    C.ZPage r p q = C.fil (p - 1) (p + q) ⊔ (C.filK (p - r) (p + q) ⊓ C.fil p (p + q)) := by
  simp only [ZPage]

/-- The `r`-th page boundary submodule
`B_{pq}^r = F_{p-1} C_{p+q} + F_{p+r-1} I_{p+q} ∩ F_p C_{p+q}`. -/
def BPage (r : ℕ) (p q : ℤ) : Submodule R (C.complex.X (p + q)) :=
  C.fil (p - 1) (p + q) ⊔ (C.filI (p + r - 1) (p + q) ⊓ C.fil p (p + q))

theorem BPage_def (r : ℕ) (p q : ℤ) :
    C.BPage r p q = C.fil (p - 1) (p + q) ⊔ (C.filI (p + r - 1) (p + q) ⊓ C.fil p (p + q)) := by
  simp only [BPage]

/-- `Z_{pq}^∞ = ⋂_r Z_{pq}^r`. -/
def ZInfty (p q : ℤ) : Submodule R (C.complex.X (p + q)) :=
  ⨅ r : ℕ, C.ZPage r p q

theorem ZInfty_def (p q : ℤ) : C.ZInfty p q = ⨅ r : ℕ, C.ZPage r p q := by
  simp only [ZInfty]

/-- `B_{pq}^∞ = ⋃_r B_{pq}^r`. -/
def BInfty (p q : ℤ) : Submodule R (C.complex.X (p + q)) :=
  ⨆ r : ℕ, C.BPage r p q

theorem BInfty_def (p q : ℤ) : C.BInfty p q = ⨆ r : ℕ, C.BPage r p q := by
  simp only [BInfty]

theorem fil_pred_le_BPage (r : ℕ) (p q : ℤ) : C.fil (p - 1) (p + q) ≤ C.BPage r p q :=
  le_sup_left

theorem BPage_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p q : ℤ) : C.BPage r₁ p q ≤ C.BPage r₂ p q := by
  refine sup_le_sup_left (inf_le_inf_right _ (C.filI_mono ?_ (p + q))) _
  omega

theorem ZPage_anti {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p q : ℤ) : C.ZPage r₂ p q ≤ C.ZPage r₁ p q := by
  refine sup_le_sup_left (inf_le_inf_right _ (C.filK_mono ?_ (p + q))) _
  omega

theorem BPage_le_ZPage (r s : ℕ) (p q : ℤ) : C.BPage s p q ≤ C.ZPage r p q :=
  sup_le_sup_left (inf_le_inf_right _ (C.filI_le_filK (p + s - 1) (p - r) (p + q))) _

theorem ZPage_le_fil (r : ℕ) (p q : ℤ) : C.ZPage r p q ≤ C.fil p (p + q) :=
  sup_le (C.mono (by omega) (p + q)) inf_le_right

theorem BInfty_le_ZInfty (p q : ℤ) : C.BInfty p q ≤ C.ZInfty p q :=
  iSup_le fun s ↦ le_iInf fun r ↦ C.BPage_le_ZPage r s p q

theorem BPage_le_BInfty (r : ℕ) (p q : ℤ) : C.BPage r p q ≤ C.BInfty p q :=
  le_iSup (fun s ↦ C.BPage s p q) r

theorem ZInfty_le_ZPage (r : ℕ) (p q : ℤ) : C.ZInfty p q ≤ C.ZPage r p q :=
  iInf_le (fun s ↦ C.ZPage s p q) r

/-- The `(p, q)` term `E_{pq}^r = Z_{pq}^r / B_{pq}^r` on page `r` (Section 3). -/
abbrev EPage (r : ℕ) (p q : ℤ) :=
  (↥(C.ZPage r p q)) ⧸ ((C.BPage r p q).comap (C.ZPage r p q).subtype)

/-- The `(p, q)` limit term `E_{pq}^∞ = Z_{pq}^∞ / B_{pq}^∞` (Section 4). -/
abbrev EInfty (p q : ℤ) :=
  (↥(C.ZInfty p q)) ⧸ ((C.BInfty p q).comap (C.ZInfty p q).subtype)

private noncomputable def quotComapIso {n₁ n₂ : ℤ} (hn : n₁ = n₂)
    (P₁ Q₁ : Submodule R (C.complex.X n₁)) (P₂ Q₂ : Submodule R (C.complex.X n₂))
    (hP : P₁.map (C.complex.XIsoOfEq hn).hom.hom = P₂)
    (hQ : Q₁.map (C.complex.XIsoOfEq hn).hom.hom = Q₂) :
    ((↥P₁) ⧸ Q₁.comap P₁.subtype) ≃ₗ[R] ((↥P₂) ⧸ Q₂.comap P₂.subtype) :=
  let eAmb : C.complex.X n₁ ≃ₗ[R] C.complex.X n₂ := (C.complex.XIsoOfEq hn).toLinearEquiv
  let eTop : ↥P₁ ≃ₗ[R] ↥P₂ :=
    { toFun := fun x ↦ ⟨eAmb x, hP ▸ Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦
        ⟨eAmb.symm y, by
          have hy : (y : C.complex.X n₂) ∈ P₁.map eAmb.toLinearMap := hP.symm ▸ y.2
          rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
          have : eAmb.symm y = x := eAmb.symm_apply_eq.mpr hxy.symm
          simpa [this] using hx⟩
      left_inv := fun x ↦ by ext; exact eAmb.symm_apply_apply x
      right_inv := fun y ↦ by ext; exact eAmb.apply_symm_apply y
      map_add' := fun x y ↦ by ext; exact eAmb.map_add x y
      map_smul' := fun c x ↦ by ext; exact eAmb.map_smul c x }
  Submodule.Quotient.equiv (Q₁.comap P₁.subtype) (Q₂.comap P₂.subtype) eTop
    (by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_comap]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hQ ▸ Submodule.mem_map_of_mem hx
      · intro hy
        have hy' : (y : C.complex.X n₂) ∈ Q₁.map eAmb.toLinearMap := hQ.symm ▸ hy
        rcases Submodule.mem_map.mp hy' with ⟨x, hx, hxy⟩
        have hxP : x ∈ P₁ := by
          have hyP : (y : C.complex.X n₂) ∈ P₁.map eAmb.toLinearMap := hP.symm ▸ y.2
          rcases Submodule.mem_map.mp hyP with ⟨x', hx', hxy'⟩
          have : x = x' := eAmb.injective (hxy.trans hxy'.symm)
          simpa [this] using hx'
        refine ⟨⟨x, hxP⟩, hx, ?_⟩
        ext
        exact hxy)

/-- Key page-differential isomorphism (Section 3):
`Z_{pq}^r / Z_{pq}^{r+1} ≃ₗ[R] B_{p-r, q+r-1}^{r+1} / B_{p-r, q+r-1}^r`,
obtained by applying Zassenhaus' butterfly lemma (`butterflyEquiv`) followed by adjointness
(`adjointButterflyEquiv`) for `d : C_{p+q} → C_{p+q-1}`. -/
noncomputable def zQuotEquivBQuot (r : ℕ) (p q : ℤ) :
    ((↥(C.ZPage r p q)) ⧸ ((C.ZPage (r + 1) p q).comap (C.ZPage r p q).subtype)) ≃ₗ[R]
      ((↥(C.BPage (r + 1) (p - r) (q + r - 1))) ⧸
        ((C.BPage r (p - r) (q + r - 1)).comap (C.BPage (r + 1) (p - r) (q + r - 1)).subtype)) :=
  have h1 :
      C.ZPage (r + 1) p q =
        C.fil (p - 1) (p + q) ⊔ (C.filK (p - r - 1) (p + q) ⊓ C.fil p (p + q)) := by
    have : p - ((r + 1 : ℕ) : ℤ) = p - r - 1 := by omega
    rw [ZPage, this]
  let step0 :
      ((↥(C.ZPage r p q)) ⧸ ((C.ZPage (r + 1) p q).comap (C.ZPage r p q).subtype)) ≃ₗ[R]
        ButterflyQuot
          (C.fil (p - 1) (p + q)) (C.fil p (p + q))
          (C.filK (p - r - 1) (p + q)) (C.filK (p - r) (p + q)) :=
    Submodule.quotEquivOfEq
      ((C.ZPage (r + 1) p q).comap (C.ZPage r p q).subtype)
      ((C.fil (p - 1) (p + q) ⊔ (C.filK (p - r - 1) (p + q) ⊓ C.fil p (p + q))).comap
        (C.fil (p - 1) (p + q) ⊔ (C.filK (p - r) (p + q) ⊓ C.fil p (p + q))).subtype)
      (by congr 1)
  let step1 :
      ButterflyQuot
          (C.fil (p - 1) (p + q)) (C.fil p (p + q))
          (C.filK (p - r - 1) (p + q)) (C.filK (p - r) (p + q)) ≃ₗ[R]
        ButterflyQuot
          (C.filK (p - r - 1) (p + q)) (C.filK (p - r) (p + q))
          (C.fil (p - 1) (p + q)) (C.fil p (p + q)) :=
    butterflyEquiv (C.mono (by omega) (p + q)) (C.filK_mono (by omega) (p + q))
  let step2 :
      ButterflyQuot
          (C.filK (p - r - 1) (p + q)) (C.filK (p - r) (p + q))
          (C.fil (p - 1) (p + q)) (C.fil p (p + q)) ≃ₗ[R]
        ButterflyQuot
          (C.fil (p - r - 1) (p + q - 1)) (C.fil (p - r) (p + q - 1))
          (C.filI (p - 1) (p + q - 1)) (C.filI p (p + q - 1)) :=
    adjointButterflyEquiv (C.d (p + q))
      (C.mono (by omega) (p + q - 1)) rfl rfl
      (C.map_d_fil (p - 1) (p + q)) (C.map_d_fil p (p + q))
  have hdeg : p + q - 1 = (p - r) + (q + r - 1) := by omega
  let step3 :
      ButterflyQuot
          (C.fil (p - r - 1) (p + q - 1)) (C.fil (p - r) (p + q - 1))
          (C.filI (p - 1) (p + q - 1)) (C.filI p (p + q - 1)) ≃ₗ[R]
        ((↥(C.BPage (r + 1) (p - r) (q + r - 1))) ⧸
          ((C.BPage r (p - r) (q + r - 1)).comap
            (C.BPage (r + 1) (p - r) (q + r - 1)).subtype)) :=
    C.quotComapIso hdeg _ _ _ _
      (by
        rw [Submodule.map_sup, C.map_XIsoOfEq_inf hdeg,
          C.map_XIsoOfEq_fil _ hdeg, C.map_XIsoOfEq_filI _ hdeg, C.map_XIsoOfEq_fil _ hdeg]
        have hp1 : (p - r) - 1 = p - r - 1 := by omega
        have hp2 : (p - r) + ((r + 1 : ℕ) : ℤ) - 1 = p := by omega
        rw [BPage, hp1, hp2])
      (by
        rw [Submodule.map_sup, C.map_XIsoOfEq_inf hdeg,
          C.map_XIsoOfEq_fil _ hdeg, C.map_XIsoOfEq_filI _ hdeg, C.map_XIsoOfEq_fil _ hdeg]
        have hp1 : (p - r) - 1 = p - r - 1 := by omega
        have hp2 : (p - r) + (r : ℤ) - 1 = p - 1 := by omega
        rw [BPage, hp1, hp2])
  step0.trans (step1.trans (step2.trans step3))

private def pageProj (r : ℕ) (p q : ℤ) :
    C.EPage r p q →ₗ[R]
      ((↥(C.ZPage r p q)) ⧸ ((C.ZPage (r + 1) p q).comap (C.ZPage r p q).subtype)) :=
  Submodule.factor (Submodule.comap_mono (C.BPage_le_ZPage (r + 1) r p q))

private def pageIncl (r : ℕ) (p q : ℤ) :
    ((↥(C.BPage (r + 1) p q)) ⧸ ((C.BPage r p q).comap (C.BPage (r + 1) p q).subtype)) →ₗ[R]
      C.EPage r p q :=
  Submodule.mapQ
    ((C.BPage r p q).comap (C.BPage (r + 1) p q).subtype)
    ((C.BPage r p q).comap (C.ZPage r p q).subtype)
    (Submodule.inclusion (C.BPage_le_ZPage r (r + 1) p q))
    (by
      intro x hx
      rw [Submodule.mem_comap] at hx ⊢
      exact hx)

private lemma pageProj_surjective (r : ℕ) (p q : ℤ) : Function.Surjective (C.pageProj r p q) := by
  dsimp [pageProj]
  exact Submodule.factor_surjective _

private lemma ker_pageProj (r : ℕ) (p q : ℤ) :
    LinearMap.ker (C.pageProj r p q) =
      ((C.ZPage (r + 1) p q).comap (C.ZPage r p q).subtype).map
        ((C.BPage r p q).comap (C.ZPage r p q).subtype).mkQ := by
  dsimp [pageProj]
  apply le_antisymm
  · intro qx hq
    rcases Submodule.Quotient.mk_surjective _ qx with ⟨x, rfl⟩
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk x = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    exact Submodule.mem_map_of_mem hq
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk x = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hx

private lemma pageIncl_injective (r : ℕ) (p q : ℤ) : Function.Injective (C.pageIncl r p q) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro qx hq
  rcases Submodule.Quotient.mk_surjective _ qx with ⟨⟨x, hx⟩, rfl⟩
  rw [LinearMap.mem_ker, pageIncl, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap] at hq
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact hq

private lemma range_pageIncl (r : ℕ) (p q : ℤ) :
    LinearMap.range (C.pageIncl r p q) =
      ((C.BPage (r + 1) p q).comap (C.ZPage r p q).subtype).map
        ((C.BPage r p q).comap (C.ZPage r p q).subtype).mkQ := by
  apply le_antisymm
  · rintro _ ⟨qx, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ qx with ⟨⟨x, hx⟩, rfl⟩
    rw [pageIncl, Submodule.mapQ_apply]
    exact Submodule.mem_map_of_mem hx
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ (C.BPage (r + 1) p q).comap (C.ZPage r p q).subtype := hx
    rw [Submodule.mem_comap] at hx'
    exact ⟨Submodule.Quotient.mk ⟨x, hx'⟩, rfl⟩

/-- Canonical isomorphism `E_{p₁, q₁}^r ≃ₗ[R] E_{p₂, q₂}^r` when `p₁ = p₂` and `q₁ = q₂`. -/
noncomputable def ePageIsoOfEq (r : ℕ) {p₁ p₂ q₁ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    C.EPage r p₁ q₁ ≃ₗ[R] C.EPage r p₂ q₂ :=
  C.quotComapIso (by omega : p₁ + q₁ = p₂ + q₂) _ _ _ _
    (by
      subst hp
      subst hq
      simp [Submodule.map_id])
    (by
      subst hp
      subst hq
      simp [Submodule.map_id])

@[simp]
theorem ePageIsoOfEq_apply_mk (r : ℕ) {p₁ p₂ q₁ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (z : ↥(C.ZPage r p₁ q₁))
    (hz : (C.complex.XIsoOfEq (by omega : p₁ + q₁ = p₂ + q₂)).hom.hom z.1 ∈ C.ZPage r p₂ q₂) :
    C.ePageIsoOfEq r hp hq (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(C.complex.XIsoOfEq (by omega : p₁ + q₁ = p₂ + q₂)).hom.hom z.1, hz⟩ := by
  simp only [ePageIsoOfEq, quotComapIso, Submodule.Quotient.equiv_apply]
  rfl

/-- The `r`-th page differential `d_{pq}^r : E_{pq}^r →ₗ[R] E_{p-r, q+r-1}^r` (Section 3). -/
noncomputable def dPage (r : ℕ) (p q : ℤ) : C.EPage r p q →ₗ[R] C.EPage r (p - r) (q + r - 1) :=
  (C.pageIncl r (p - r) (q + r - 1)).comp
    ((C.zQuotEquivBQuot r p q).toLinearMap.comp (C.pageProj r p q))

/-- Explicit action of `d_{pq}^0` on a quotient class `⟦z⟧ ∈ E_{pq}^0` (Section 5). -/
theorem dPage_zero_apply_mk (p q : ℤ) (z : ↥(C.ZPage 0 p q))
    (hz : (C.complex.XIsoOfEq
        (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))).hom.hom
      (C.d (p + q) z.1) ∈ C.ZPage 0 (p - ((0 : ℕ) : ℤ)) (q + ((0 : ℕ) : ℤ) - 1)) :
    C.dPage 0 p q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(C.complex.XIsoOfEq
            (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))).hom.hom
          (C.d (p + q) z.1), hz⟩ := by
  have hzFil : z.1 ∈ C.fil p (p + q) := C.ZPage_le_fil 0 p q z.2
  have hzK : z.1 ∈ C.filK (p - ((0 : ℕ) : ℤ)) (p + q) := by
    have h0 : p - ((0 : ℕ) : ℤ) = p := by omega
    rw [h0]
    exact C.fil_le_filK p (p + q) hzFil
  have hzInf : z.1 ∈ C.filK (p - ((0 : ℕ) : ℤ)) (p + q) ⊓ C.fil p (p + q) :=
    Submodule.mem_inf.mpr ⟨hzK, hzFil⟩
  dsimp only [filK] at hzK hzInf
  simp only [dPage, LinearMap.comp_apply, LinearEquiv.coe_coe, pageProj, zQuotEquivBQuot]
  have hdeg : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1) := by omega
  change C.pageIncl 0 (p - ((0 : ℕ) : ℤ)) (q + ((0 : ℕ) : ℤ) - 1)
    (C.quotComapIso hdeg _ _ _ _
      (by
        rw [Submodule.map_sup, C.map_XIsoOfEq_inf hdeg,
          C.map_XIsoOfEq_fil _ hdeg, C.map_XIsoOfEq_filI _ hdeg, C.map_XIsoOfEq_fil _ hdeg]
        have hp1 : (p - ((0 : ℕ) : ℤ)) - 1 = p - ((0 : ℕ) : ℤ) - 1 := by omega
        have hp2 : (p - ((0 : ℕ) : ℤ)) + ((0 + 1 : ℕ) : ℤ) - 1 = p := by omega
        rw [BPage, hp1, hp2])
      (by
        rw [Submodule.map_sup, C.map_XIsoOfEq_inf hdeg,
          C.map_XIsoOfEq_fil _ hdeg, C.map_XIsoOfEq_filI _ hdeg, C.map_XIsoOfEq_fil _ hdeg]
        have hp1 : (p - ((0 : ℕ) : ℤ)) - 1 = p - ((0 : ℕ) : ℤ) - 1 := by omega
        have hp2 : (p - ((0 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) - 1 = p - 1 := by omega
        rw [BPage, hp1, hp2])
      (adjointButterflyEquiv (C.d (p + q))
        (C.mono (by omega) (p + q - 1)) rfl rfl
        (C.map_d_fil (p - 1) (p + q)) (C.map_d_fil p (p + q))
        (butterflyEquiv (C.mono (by omega) (p + q)) (C.filK_mono (by omega) (p + q))
          (Submodule.Quotient.mk ⟨z.1, Submodule.mem_sup_right hzInf⟩)))) = _
  erw [butterflyEquiv_apply_mk, adjointButterflyEquiv_apply, functorialButterfly_apply_mk]
  · rfl
  · exact hzInf

/-- The incoming `r`-th page differential `d_{p+r, q-r+1}^r : E_{p+r, q-r+1}^r →ₗ[R] E_{pq}^r`
(Section 3). -/
noncomputable def dPageIn (r : ℕ) (p q : ℤ) : C.EPage r (p + r) (q - r + 1) →ₗ[R] C.EPage r p q :=
  (C.ePageIsoOfEq r (by omega) (by omega)).toLinearMap.comp (C.dPage r (p + r) (q - r + 1))

private lemma ker_comp_of_injective {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module R M₁] [Module R M₂] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hg : Function.Injective g) :
    LinearMap.ker (g.comp f) = LinearMap.ker f := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun h ↦ hg (h.trans (map_zero g).symm), fun h ↦ by rw [h, map_zero]⟩

/-- Kernel of the `r`-th page differential (Section 3):
`ker d_{pq}^r = Z_{pq}^{r+1} / B_{pq}^r`. -/
theorem ker_dPage (r : ℕ) (p q : ℤ) :
    LinearMap.ker (C.dPage r p q) =
      ((C.ZPage (r + 1) p q).comap (C.ZPage r p q).subtype).map
        ((C.BPage r p q).comap (C.ZPage r p q).subtype).mkQ := by
  have hinj :
      Function.Injective
        ((C.pageIncl r (p - r) (q + r - 1)).comp (C.zQuotEquivBQuot r p q).toLinearMap) :=
    (C.pageIncl_injective r (p - r) (q + r - 1)).comp (C.zQuotEquivBQuot r p q).injective
  rw [dPage, ← LinearMap.comp_assoc, ker_comp_of_injective _ _ hinj, C.ker_pageProj]

private lemma range_dPage_transport (r : ℕ) {p' q' p q : ℤ}
    (hp : p' - r = p) (hq : q' + r - 1 = q) :
    LinearMap.range ((C.ePageIsoOfEq r hp hq).toLinearMap.comp (C.dPage r p' q')) =
      ((C.BPage (r + 1) p q).comap (C.ZPage r p q).subtype).map
        ((C.BPage r p q).comap (C.ZPage r p q).subtype).mkQ := by
  subst hp
  subst hq
  have hsurj :
      Function.Surjective
        ((C.zQuotEquivBQuot r p' q').toLinearMap.comp (C.pageProj r p' q')) :=
    (C.zQuotEquivBQuot r p' q').surjective.comp (C.pageProj_surjective r p' q')
  rw [dPage, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
    C.range_pageIncl]
  have hid : C.ePageIsoOfEq r (rfl : p' - r = p' - r) (rfl : q' + r - 1 = q' + r - 1) =
      LinearEquiv.refl R _ := by
    ext x
    rcases Submodule.Quotient.mk_surjective _ x with ⟨z, rfl⟩
    rfl
  rw [hid]
  simp

/-- Image of the incoming `r`-th page differential (Section 3):
`im d_{p+r, q-r+1}^r = B_{pq}^{r+1} / B_{pq}^r`. -/
theorem range_dPageIn (r : ℕ) (p q : ℤ) :
    LinearMap.range (C.dPageIn r p q) =
      ((C.BPage (r + 1) p q).comap (C.ZPage r p q).subtype).map
        ((C.BPage r p q).comap (C.ZPage r p q).subtype).mkQ :=
  C.range_dPage_transport r (by omega) (by omega)

/-- The page differential squares to zero: `d^r ∘ d^r = 0` (Section 3). -/
theorem dPage_comp_dPage (r : ℕ) (p q : ℤ) :
    (C.dPage r (p - r) (q + r - 1)).comp (C.dPage r p q) = 0 := by
  rw [← LinearMap.range_le_ker_iff, C.ker_dPage]
  have hsurj :
      Function.Surjective
        ((C.zQuotEquivBQuot r p q).toLinearMap.comp (C.pageProj r p q)) :=
    (C.zQuotEquivBQuot r p q).surjective.comp (C.pageProj_surjective r p q)
  rw [dPage, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
    C.range_pageIncl]
  exact Submodule.map_mono
    (Submodule.comap_mono (C.BPage_le_ZPage (r + 1) (r + 1) (p - r) (q + r - 1)))

/-- The `(r+1)`-st page is the homology of the `r`-th page (Section 3):
`ker d_{pq}^r / im d_{p+r, q-r+1}^r ≃ₗ[R] E_{pq}^{r+1}`. -/
noncomputable def pageHomologyEquiv (r : ℕ) (p q : ℤ) :
    ((↥(LinearMap.ker (C.dPage r p q))) ⧸
      ((LinearMap.range (C.dPageIn r p q)).comap
        (LinearMap.ker (C.dPage r p q)).subtype)) ≃ₗ[R]
      C.EPage (r + 1) p q :=
  let B₀ := (C.BPage r p q).comap (C.ZPage r p q).subtype
  let B₁ := (C.BPage (r + 1) p q).comap (C.ZPage r p q).subtype
  let Z₁ := (C.ZPage (r + 1) p q).comap (C.ZPage r p q).subtype
  have hKer : LinearMap.ker (C.dPage r p q) = Z₁.map B₀.mkQ := C.ker_dPage r p q
  have hIm : LinearMap.range (C.dPageIn r p q) = B₁.map B₀.mkQ := C.range_dPageIn r p q
  let step1 :
      ((↥(LinearMap.ker (C.dPage r p q))) ⧸
        ((LinearMap.range (C.dPageIn r p q)).comap
          (LinearMap.ker (C.dPage r p q)).subtype)) ≃ₗ[R]
        ((↥(Z₁.map B₀.mkQ)) ⧸ ((B₁.map B₀.mkQ).comap (Z₁.map B₀.mkQ).subtype)) :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hKer) (by ext x; simp [hIm])
  let embedZ : ↥(C.ZPage (r + 1) p q) →ₗ[R] ↥(Z₁.map B₀.mkQ) :=
    { toFun := fun x ↦
        ⟨B₀.mkQ ⟨x.1, C.ZPage_anti (Nat.le_succ r) p q x.2⟩,
          Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦
        Subtype.ext (map_add B₀.mkQ
          ⟨x.1, C.ZPage_anti (Nat.le_succ r) p q x.2⟩
          ⟨y.1, C.ZPage_anti (Nat.le_succ r) p q y.2⟩)
      map_smul' := fun c x ↦
        Subtype.ext (map_smul B₀.mkQ c ⟨x.1, C.ZPage_anti (Nat.le_succ r) p q x.2⟩) }
  let liftToKer : ↥(C.ZPage (r + 1) p q) →ₗ[R]
      ((↥(Z₁.map B₀.mkQ)) ⧸ ((B₁.map B₀.mkQ).comap (Z₁.map B₀.mkQ).subtype)) :=
    ((B₁.map B₀.mkQ).comap (Z₁.map B₀.mkQ).subtype).mkQ.comp embedZ
  have hKerLift :
      LinearMap.ker liftToKer =
        (C.BPage (r + 1) p q).comap (C.ZPage (r + 1) p q).subtype := by
    ext x
    simp only [liftToKer, embedZ, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    constructor
    · rintro ⟨w, hwB₁, hwEq⟩
      have hsub : w - ⟨x.1, C.ZPage_anti (Nat.le_succ r) p q x.2⟩ ∈ B₀ := by
        rw [← Submodule.ker_mkQ B₀, LinearMap.mem_ker, map_sub]
        have hwEq' : B₀.mkQ w = B₀.mkQ ⟨x.1, C.ZPage_anti (Nat.le_succ r) p q x.2⟩ := hwEq
        rw [hwEq', sub_self]
      have hB₀B₁ : B₀ ≤ B₁ := Submodule.comap_mono (C.BPage_mono (Nat.le_succ r) p q)
      have hxB₁ : (⟨x.1, C.ZPage_anti (Nat.le_succ r) p q x.2⟩ : ↥(C.ZPage r p q)) ∈ B₁ := by
        have := sub_mem hwB₁ (hB₀B₁ hsub)
        simpa using this
      exact hxB₁
    · intro hxB₁
      refine ⟨⟨x.1, C.ZPage_anti (Nat.le_succ r) p q x.2⟩, hxB₁, rfl⟩
  let descMap :
      C.EPage (r + 1) p q →ₗ[R]
        ((↥(Z₁.map B₀.mkQ)) ⧸ ((B₁.map B₀.mkQ).comap (Z₁.map B₀.mkQ).subtype)) :=
    ((C.BPage (r + 1) p q).comap (C.ZPage (r + 1) p q).subtype).liftQ liftToKer
      (le_of_eq hKerLift.symm)
  have hDescBij : Function.Bijective descMap := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq hKerLift)]
    · intro qy
      rcases Submodule.Quotient.mk_surjective _ qy with ⟨⟨u, z, hzZ₁, rfl⟩, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨z.1, hzZ₁⟩, rfl⟩
  step1.trans (LinearEquiv.ofBijective descMap hDescBij).symm

end FilteredChainComplex

end Papers.arxiv_2002_06394
