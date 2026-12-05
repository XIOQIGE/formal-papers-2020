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

public import Papers.arxiv_2002_06394.SpectralSequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Convergence Theorem and Computation of the `E^0` Page

This module formalizes Sections 4 and 5 of Rui Xiong, *A short proof of Spectral Sequences of
Filtered Complexes* (`arXiv:2002.06394v1`).

## Main declarations

- `FilteredChainComplex.IsExhaustive`, `FilteredChainComplex.IsBoundedBelow`: exhaustiveness
  (`⋃_p F_p C_n = C_n`) and boundedness below (`F_{p₀} C_n = 0` for `p₀ ≪ 0`) of a filtration.
- `FilteredChainComplex.filHomology`: the induced filtration
  `F_p H_n = im d + (F_p C_n ⊓ ker d)` inside `C_n`, projecting onto the induced filtration
  `FilteredChainComplex.homologyFil` on `H_n(C_•) = ker d / im d`.
- `FilteredChainComplex.eInftyEquivGradedHomology`: Theorem 8,
  `E_{pq}^∞ ≃ₗ[R] F_p H_{p+q} / F_{p-1} H_{p+q}` for any exhaustive, bounded-below filtration.
- `FilteredChainComplex.iSup_filHomology_eq_ker`,
  `FilteredChainComplex.iInf_filHomology_eq_range`: exhaustiveness (`⋃_p F_p H_n = ker d`) and
  boundedness below (`⋂_p F_p H_n = im d`) of the induced filtration on homology.
- `FilteredChainComplex.ZPage_zero_eq`, `FilteredChainComplex.BPage_zero_eq`,
  `FilteredChainComplex.ePageZeroEquiv`, `FilteredChainComplex.dPageZero_comm`: Section 5
  identifications `Z_{pq}^0 = F_p C_{p+q}`, `B_{pq}^0 = F_{p-1} C_{p+q}`,
  `E_{pq}^0 ≃ₗ[R] F_p C_{p+q} / F_{p-1} C_{p+q}`, and agreement of `d_{pq}^0` with the map
  induced by `d`.

## Source correspondence

- Section 4: `IsExhaustive`, `IsBoundedBelow`, `ZInfty_eq_sup_inf`,
  `BInfty_eq_sup_inf`, `filHomology`, `eInftyEquivGradedHomology`,
  `eInftyEquivGradedHomologyQuot`, `iSup_filHomology_eq_ker`, `iInf_filHomology_eq_range`.
- Section 5 (`Computation of E_{pq}^0`): `ZPage_zero_eq`, `BPage_zero_eq`, `ePageZeroEquiv`,
  `gradedZeroDiff`, `dPageZero_comm`.

## Formalization Notes

In Section 5 of `arXiv:2002.06394v1` (lines 227 and 233 of the source TeX), the right-hand
sides of `Z_{pq}^0` and `B_{pq}^0` appear transposed as `Z_{pq}^0 = F_{p-1} C_{p+q}` and
`B_{pq}^0 = F_p C_{p+q}`, even though the immediately following line correctly states
`E_{pq}^0 = Z_{pq}^0 / B_{pq}^0 = F_p C_{p+q} / F_{p-1} C_{p+q}`. `ZPage_zero_eq` and
`BPage_zero_eq` formalize the true identities, and `section5_swapped_rhs_counterexample`
exhibits a filtered complex where the swapped formulas fail.
-/

public section

namespace Papers.arxiv_2002_06394

universe u v

namespace FilteredChainComplex

section ConvergenceAndZeroPage

variable {R : Type u} [Ring R] (C : FilteredChainComplex.{u, v} R)

/-- A filtration `F` on `C_•` is exhaustive if `⋃_p F_p C_n = C_n` in every degree `n`
(Section 4). -/
def IsExhaustive : Prop :=
  ∀ n : ℤ, C.filPosInfty n = ⊤

/-- A filtration `F` on `C_•` is bounded below if in every degree `n` there exists `p₀ : ℤ`
with `F_{p₀} C_n = ⊥` (hence `F_p C_n = ⊥` for all `p ≤ p₀` and `⋂_p F_p C_n = ⊥`,
Section 4). -/
def IsBoundedBelow : Prop :=
  ∀ n : ℤ, ∃ p₀ : ℤ, C.fil p₀ n = ⊥

theorem IsBoundedBelow.fil_eq_bot_of_le (hbb : C.IsBoundedBelow) (n : ℤ) :
    ∃ p₀ : ℤ, ∀ p ≤ p₀, C.fil p n = ⊥ := by
  rcases hbb n with ⟨p₀, hp₀⟩
  refine ⟨p₀, fun p hp ↦ ?_⟩
  exact le_bot_iff.mp (hp₀ ▸ C.mono hp n)

theorem IsBoundedBelow.filNegInfty_eq_bot (hbb : C.IsBoundedBelow) (n : ℤ) :
    C.filNegInfty n = ⊥ := by
  rcases hbb n with ⟨p₀, hp₀⟩
  rw [C.filNegInfty_def]
  exact le_bot_iff.mp (hp₀ ▸ iInf_le (fun p ↦ C.fil p n) p₀)

theorem IsExhaustive.filPosInfty_eq_top (hexh : C.IsExhaustive) (n : ℤ) :
    C.filPosInfty n = ⊤ :=
  hexh n

private lemma iInf_filK_eq_ker (hbb : C.IsBoundedBelow) (p n : ℤ) :
    (⨅ r : ℕ, C.filK (p - r) n) = LinearMap.ker (C.d n) := by
  apply le_antisymm
  · rcases hbb (n - 1) with ⟨p₀, hp₀⟩
    let r₀ : ℕ := (p - p₀).toNat
    have hr₀ : p - (r₀ : ℤ) ≤ p₀ := by omega
    have hbot : C.fil (p - (r₀ : ℤ)) (n - 1) = ⊥ :=
      le_bot_iff.mp (hp₀ ▸ C.mono hr₀ (n - 1))
    calc
      (⨅ r : ℕ, C.filK (p - r) n) ≤ C.filK (p - r₀) n := iInf_le _ r₀
      _ = (C.fil (p - (r₀ : ℤ)) (n - 1)).comap (C.d n) := C.filK_def (p - r₀) n
      _ = (⊥ : Submodule R (C.complex.X (n - 1))).comap (C.d n) := by rw [hbot]
      _ = LinearMap.ker (C.d n) := rfl
  · refine le_iInf fun r x hx ↦ ?_
    rw [C.filK_def, Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact zero_mem _

private lemma iSup_filI_eq_range (hexh : C.IsExhaustive) (p n : ℤ) :
    (⨆ r : ℕ, C.filI (p + r - 1) n) = LinearMap.range (C.dSucc n) := by
  apply le_antisymm
  · refine iSup_le fun r y hy ↦ ?_
    rw [C.filI_def] at hy
    rcases Submodule.mem_map.mp hy with ⟨x, _, rfl⟩
    exact LinearMap.mem_range_self _ x
  · rintro _ ⟨x, rfl⟩
    have hxTop : x ∈ ⨆ m : ℤ, C.fil m (n + 1) := by
      rw [← C.filPosInfty_def, hexh (n + 1)]
      trivial
    have hdir : Directed (· ≤ ·) (fun m : ℤ ↦ C.fil m (n + 1)) :=
      fun m₁ m₂ ↦ ⟨max m₁ m₂, C.mono (le_max_left m₁ m₂) _, C.mono (le_max_right m₁ m₂) _⟩
    rcases (Submodule.mem_iSup_of_directed _ hdir).mp hxTop with ⟨m, hxm⟩
    let r : ℕ := (m - p + 1).toNat
    have hm : m ≤ p + (r : ℤ) - 1 := by omega
    refine Submodule.mem_iSup_of_mem r ?_
    rw [C.filI_def]
    exact Submodule.mem_map_of_mem (C.mono hm (n + 1) hxm)

/-- Under boundedness below, `Z_{pq}^∞ = F_{p-1} C_{p+q} + (ker d ⊓ F_p C_{p+q})`
(Section 4, display preceding Theorem 8). -/
theorem ZInfty_eq_sup_inf (hbb : C.IsBoundedBelow) (p q : ℤ) :
    C.ZInfty p q =
      C.fil (p - 1) (p + q) ⊔ (LinearMap.ker (C.d (p + q)) ⊓ C.fil p (p + q)) := by
  rcases hbb (p + q - 1) with ⟨p₀, hp₀⟩
  let r₀ : ℕ := (p - p₀).toNat
  have hmin : ∀ r : ℕ, C.filK (p - r₀) (p + q) ≤ C.filK (p - r) (p + q) := by
    intro r
    have hr₀ : p - (r₀ : ℤ) ≤ p₀ := by omega
    have hbot : C.fil (p - (r₀ : ℤ)) (p + q - 1) = ⊥ :=
      le_bot_iff.mp (hp₀ ▸ C.mono hr₀ (p + q - 1))
    intro x hx
    rw [C.filK_def, Submodule.mem_comap, hbot, Submodule.mem_bot] at hx
    rw [C.filK_def, Submodule.mem_comap, hx]
    exact zero_mem _
  calc
    C.ZInfty p q =
        ⨅ r : ℕ, (C.fil (p - 1) (p + q) ⊔ (C.filK (p - r) (p + q) ⊓ C.fil p (p + q))) := by
      simp only [C.ZInfty_def, C.ZPage_def]
    _ = C.fil (p - 1) (p + q) ⊔ ((⨅ r : ℕ, C.filK (p - r) (p + q)) ⊓ C.fil p (p + q)) :=
        iInf_sup_inf_of_exists_le (fun r : ℕ ↦ C.filK (p - r) (p + q)) ⟨r₀, hmin⟩
    _ = C.fil (p - 1) (p + q) ⊔ (LinearMap.ker (C.d (p + q)) ⊓ C.fil p (p + q)) := by
        rw [C.iInf_filK_eq_ker hbb p (p + q)]

/-- Under exhaustiveness, `B_{pq}^∞ = F_{p-1} C_{p+q} + (im d ⊓ F_p C_{p+q})`
(Section 4, display preceding Theorem 8). -/
theorem BInfty_eq_sup_inf (hexh : C.IsExhaustive) (p q : ℤ) :
    C.BInfty p q =
      C.fil (p - 1) (p + q) ⊔ (LinearMap.range (C.dSucc (p + q)) ⊓ C.fil p (p + q)) := by
  have hdir : Directed (· ≤ ·) (fun r : ℕ ↦ C.filI (p + r - 1) (p + q)) := by
    intro r₁ r₂
    refine ⟨max r₁ r₂, C.filI_mono ?_ (p + q), C.filI_mono ?_ (p + q)⟩ <;> omega
  calc
    C.BInfty p q =
        ⨆ r : ℕ, (C.fil (p - 1) (p + q) ⊔ (C.filI (p + r - 1) (p + q) ⊓ C.fil p (p + q))) := by
      simp only [C.BInfty_def, C.BPage_def]
    _ = C.fil (p - 1) (p + q) ⊔ ((⨆ r : ℕ, C.filI (p + r - 1) (p + q)) ⊓ C.fil p (p + q)) :=
        iSup_sup_inf_of_directed (fun r : ℕ ↦ C.filI (p + r - 1) (p + q)) hdir
          (C.mono (by omega : p - 1 ≤ p) (p + q))
    _ = C.fil (p - 1) (p + q) ⊔ (LinearMap.range (C.dSucc (p + q)) ⊓ C.fil p (p + q)) := by
        rw [C.iSup_filI_eq_range hexh p (p + q)]

/-- Preimage in `C_n` of the induced filtration on homology:
`F_p H_n = im d + (F_p C_n ⊓ ker d)` (Section 4). -/
def filHomology (p n : ℤ) : Submodule R (C.complex.X n) :=
  LinearMap.range (C.dSucc n) ⊔ (C.fil p n ⊓ LinearMap.ker (C.d n))

theorem filHomology_mono {p₁ p₂ : ℤ} (hp : p₁ ≤ p₂) (n : ℤ) :
    C.filHomology p₁ n ≤ C.filHomology p₂ n :=
  sup_le_sup_left (inf_le_inf_right _ (C.mono hp n)) _

theorem range_le_filHomology (p n : ℤ) :
    LinearMap.range (C.dSucc n) ≤ C.filHomology p n :=
  le_sup_left

theorem filHomology_le_ker (p n : ℤ) :
    C.filHomology p n ≤ LinearMap.ker (C.d n) := by
  refine sup_le ?_ inf_le_right
  rintro _ ⟨x, rfl⟩
  exact C.d_dSucc_apply n x

/-- The `n`-th homology module `H_n(C_•) = ker d_n / im d_{n+1}` expressed as a submodule
quotient of `ker d_n`. -/
abbrev homologyQuot (n : ℤ) :=
  (↥(LinearMap.ker (C.d n))) ⧸
    ((LinearMap.range (C.dSucc n)).comap (LinearMap.ker (C.d n)).subtype)

/-- The induced filtration `F_p H_n` on `H_n(C_•) = ker d_n / im d_{n+1}` (Section 4). -/
def homologyFil (p n : ℤ) : Submodule R (C.homologyQuot n) :=
  ((C.filHomology p n).comap (LinearMap.ker (C.d n)).subtype).map
    ((LinearMap.range (C.dSucc n)).comap (LinearMap.ker (C.d n)).subtype).mkQ

/-- Canonical isomorphism between `homologyQuot n` and the categorical homology
`C.complex.homology n`. -/
noncomputable def homologyQuotEquivComplexHomology (n : ℤ) :
    C.homologyQuot n ≃ₗ[R] (C.complex.homology n) :=
  let S := C.complex.sc' (n + 1) n (n - 1)
  have hS : C.complex.homology n ≅ S.homology :=
    C.complex.homologyIsoSc' (n + 1) n (n - 1) (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)
  have hMod : S.homology ≅ S.moduleCatLeftHomologyData.H := S.moduleCatHomologyIso
  have hKerEq : LinearMap.ker S.g.hom = LinearMap.ker (C.d n) := by
    change LinearMap.ker (C.complex.d n (n - 1)).hom = LinearMap.ker (C.d n)
    rw [C.d_def]
  have hRangeEq : LinearMap.range S.f.hom = LinearMap.range (C.dSucc n) := by
    change LinearMap.range (C.complex.d (n + 1) n).hom = LinearMap.range (C.dSucc n)
    rw [C.dSucc_def]
  let eKer :
      ((↥(LinearMap.ker (C.d n))) ⧸
        ((LinearMap.range (C.dSucc n)).comap (LinearMap.ker (C.d n)).subtype)) ≃ₗ[R]
        ((↥(LinearMap.ker S.g.hom)) ⧸
          ((LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype)) :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hKerEq.symm)
      (by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.ofEq,
          Submodule.coe_subtype, hRangeEq]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hw
        · intro hx
          exact ⟨⟨x.1, hKerEq ▸ x.2⟩, hx, rfl⟩)
  have hRangeToCycles :
      LinearMap.range (CategoryTheory.ShortComplex.moduleCatToCycles S) =
        (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype := by
    ext x
    simp only [LinearMap.mem_range, CategoryTheory.ShortComplex.moduleCatToCycles,
      Subtype.ext_iff, Submodule.mem_comap, Submodule.coe_subtype]
    rfl
  let eQuot :
      ((↥(LinearMap.ker S.g.hom)) ⧸
        ((LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype)) ≃ₗ[R]
        ((↥(LinearMap.ker S.g.hom)) ⧸
          LinearMap.range (CategoryTheory.ShortComplex.moduleCatToCycles S)) :=
    Submodule.quotEquivOfEq _ _ hRangeToCycles.symm
  (eKer.trans eQuot).trans ((hS ≪≫ hMod).symm.toLinearEquiv)

/-- Canonical isomorphism identifying the graded pieces of `homologyFil` on `H_n(C_•)` with
`F_p H_n / F_{p-1} H_n` inside `C_n`. -/
noncomputable def gradedHomologyQuotEquiv (p n : ℤ) :
    ((↥(C.homologyFil p n)) ⧸
      ((C.homologyFil (p - 1) n).comap (C.homologyFil p n).subtype)) ≃ₗ[R]
      ((↥(C.filHomology p n)) ⧸
        ((C.filHomology (p - 1) n).comap (C.filHomology p n).subtype)) :=
  let K := LinearMap.ker (C.d n)
  let B := (LinearMap.range (C.dSucc n)).comap K.subtype
  let Fp := (C.filHomology p n).comap K.subtype
  let Fp1 := (C.filHomology (p - 1) n).comap K.subtype
  let stepA :
      ((↥(C.homologyFil p n)) ⧸
        ((C.homologyFil (p - 1) n).comap (C.homologyFil p n).subtype)) ≃ₗ[R]
        ((↥Fp) ⧸ Fp1.comap Fp.subtype) := by
    let proj : ↥Fp →ₗ[R] ↥(C.homologyFil p n) :=
      { toFun := fun x ↦ ⟨B.mkQ x.1, Submodule.mem_map_of_mem x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add B.mkQ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul B.mkQ c x.1) }
    let liftMap : ↥Fp →ₗ[R]
        ((↥(C.homologyFil p n)) ⧸
          ((C.homologyFil (p - 1) n).comap (C.homologyFil p n).subtype)) :=
      ((C.homologyFil (p - 1) n).comap (C.homologyFil p n).subtype).mkQ.comp proj
    have hKerLift : LinearMap.ker liftMap = Fp1.comap Fp.subtype := by
      ext x
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (proj x) = 0 ↔ x ∈ Fp1.comap Fp.subtype
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_comap]
      simp only [homologyFil, Submodule.mem_map, proj]
      constructor
      · rintro ⟨w, hwFp1, hwEq⟩
        have hsub : w - x.1 ∈ B := by
          rw [← Submodule.ker_mkQ B, LinearMap.mem_ker, map_sub]
          have hwEq' : B.mkQ w = B.mkQ x.1 := hwEq
          rw [hwEq', sub_self]
        have hBFp1 : B ≤ Fp1 := Submodule.comap_mono (C.range_le_filHomology (p - 1) n)
        change x.1.1 ∈ C.filHomology (p - 1) n
        have := sub_mem hwFp1 (hBFp1 hsub)
        simpa using this
      · intro hxFp1
        exact ⟨x.1, hxFp1, rfl⟩
    let desc :
        ((↥Fp) ⧸ Fp1.comap Fp.subtype) →ₗ[R]
          ((↥(C.homologyFil p n)) ⧸
            ((C.homologyFil (p - 1) n).comap (C.homologyFil p n).subtype)) :=
      (Fp1.comap Fp.subtype).liftQ liftMap (le_of_eq hKerLift.symm)
    have hBij : Function.Bijective desc := by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq hKerLift)]
      · intro qy
        rcases Submodule.Quotient.mk_surjective _ qy with ⟨⟨u, z, hzFp, rfl⟩, rfl⟩
        exact ⟨Submodule.Quotient.mk ⟨z, hzFp⟩, rfl⟩
    exact (LinearEquiv.ofBijective desc hBij).symm
  let eTop : ↥Fp ≃ₗ[R] ↥(C.filHomology p n) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, C.filHomology_le_ker p n y.2⟩, y.2⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl
      map_add' := fun x y ↦ by ext; rfl
      map_smul' := fun c x ↦ by ext; rfl }
  let stepB :
      ((↥Fp) ⧸ Fp1.comap Fp.subtype) ≃ₗ[R]
        ((↥(C.filHomology p n)) ⧸
          ((C.filHomology (p - 1) n).comap (C.filHomology p n).subtype)) :=
    Submodule.Quotient.equiv _ _ eTop
      (by
        ext y
        simp only [Submodule.mem_map, Submodule.mem_comap, eTop,
          Submodule.coe_subtype, Fp1]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hw
        · intro hy
          exact ⟨⟨⟨y.1, C.filHomology_le_ker p n y.2⟩, y.2⟩, hy, rfl⟩)
  stepA.trans stepB

/-- **Convergence Theorem** (Theorem 8, ):
if the filtration `F` on `C_•` is exhaustive and bounded below, then for all `p, q : ℤ`,
`E_{pq}^∞ ≃ₗ[R] (im d + F_p C_{p+q} ∩ ker d) / (im d + F_{p-1} C_{p+q} ∩ ker d)`. -/
noncomputable def eInftyEquivGradedHomology
    (hexh : C.IsExhaustive) (hbb : C.IsBoundedBelow) (p q : ℤ) :
    C.EInfty p q ≃ₗ[R]
      ((↥(C.filHomology p (p + q))) ⧸
        ((C.filHomology (p - 1) (p + q)).comap (C.filHomology p (p + q)).subtype)) :=
  have hImKer : LinearMap.range (C.dSucc (p + q)) ≤ LinearMap.ker (C.d (p + q)) := by
    rintro _ ⟨z, rfl⟩
    exact C.d_dSucc_apply (p + q) z
  let step0 :
      C.EInfty p q ≃ₗ[R]
        ButterflyQuot (C.fil (p - 1) (p + q)) (C.fil p (p + q))
          (LinearMap.range (C.dSucc (p + q))) (LinearMap.ker (C.d (p + q))) :=
    Submodule.Quotient.equiv _ _
      (LinearEquiv.ofEq _ _ (C.ZInfty_eq_sup_inf hbb p q))
      (by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.ofEq,
          Submodule.coe_subtype, C.BInfty_eq_sup_inf hexh p q]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hw
        · intro hx
          have hxZ : x.1 ∈ C.ZInfty p q := by
            rw [C.ZInfty_eq_sup_inf hbb p q]
            exact sup_le_sup_left (inf_le_inf_right _ hImKer) _ hx
          exact ⟨⟨x.1, hxZ⟩, hx, rfl⟩)
  step0.trans (butterflyEquiv (C.mono (by omega : p - 1 ≤ p) (p + q)) hImKer)

/-- Variant of Theorem 8 expressed directly on the induced filtration
`homologyFil` of `H_{p+q}(C_•)`. -/
noncomputable def eInftyEquivGradedHomologyQuot
    (hexh : C.IsExhaustive) (hbb : C.IsBoundedBelow) (p q : ℤ) :
    C.EInfty p q ≃ₗ[R]
      ((↥(C.homologyFil p (p + q))) ⧸
        ((C.homologyFil (p - 1) (p + q)).comap (C.homologyFil p (p + q)).subtype)) :=
  (C.eInftyEquivGradedHomology hexh hbb p q).trans (C.gradedHomologyQuotEquiv p (p + q)).symm

/-- Exhaustiveness of the induced filtration on homology (Section 4):
`⋃_p F_p H_n = ker d`. -/
theorem iSup_filHomology_eq_ker (hexh : C.IsExhaustive) (n : ℤ) :
    (⨆ p : ℤ, C.filHomology p n) = LinearMap.ker (C.d n) := by
  have hdir : Directed (· ≤ ·) (fun p : ℤ ↦ C.fil p n) :=
    fun p₁ p₂ ↦ ⟨max p₁ p₂, C.mono (le_max_left p₁ p₂) n, C.mono (le_max_right p₁ p₂) n⟩
  have hle : LinearMap.range (C.dSucc n) ≤ LinearMap.ker (C.d n) := by
    rintro _ ⟨x, rfl⟩
    exact C.d_dSucc_apply n x
  calc
    (⨆ p : ℤ, C.filHomology p n) =
        ⨆ p : ℤ, (LinearMap.range (C.dSucc n) ⊔ (C.fil p n ⊓ LinearMap.ker (C.d n))) := rfl
    _ = LinearMap.range (C.dSucc n) ⊔ ((⨆ p : ℤ, C.fil p n) ⊓ LinearMap.ker (C.d n)) :=
        iSup_sup_inf_of_directed (fun p : ℤ ↦ C.fil p n) hdir hle
    _ = LinearMap.range (C.dSucc n) ⊔ (⊤ ⊓ LinearMap.ker (C.d n)) := by
        rw [← C.filPosInfty_def, hexh n]
    _ = LinearMap.ker (C.d n) := by
        rw [top_inf_eq, sup_eq_right.mpr hle]

/-- Boundedness below of the induced filtration on homology (Section 4):
`⋂_p F_p H_n = im d`. -/
theorem iInf_filHomology_eq_range (hbb : C.IsBoundedBelow) (n : ℤ) :
    (⨅ p : ℤ, C.filHomology p n) = LinearMap.range (C.dSucc n) := by
  rcases hbb.fil_eq_bot_of_le C n with ⟨p₀, hp₀⟩
  calc
    (⨅ p : ℤ, C.filHomology p n) =
        ⨅ p : ℤ, (LinearMap.range (C.dSucc n) ⊔ (C.fil p n ⊓ LinearMap.ker (C.d n))) := rfl
    _ = LinearMap.range (C.dSucc n) ⊔ ((⨅ p : ℤ, C.fil p n) ⊓ LinearMap.ker (C.d n)) :=
        iInf_sup_inf_of_exists_le (fun p : ℤ ↦ C.fil p n)
          ⟨p₀, fun p ↦ by rw [hp₀ p₀ le_rfl]; exact bot_le⟩
    _ = LinearMap.range (C.dSucc n) ⊔ (⊥ ⊓ LinearMap.ker (C.d n)) := by
        rw [← C.filNegInfty_def, hbb.filNegInfty_eq_bot C n]
    _ = LinearMap.range (C.dSucc n) := by
        rw [bot_inf_eq, sup_bot_eq]

/-- `Z_{pq}^0 = F_p C_{p+q}` (Section 5). -/
theorem ZPage_zero_eq (p q : ℤ) :
    C.ZPage 0 p q = C.fil p (p + q) := by
  have h0 : p - ((0 : ℕ) : ℤ) = p := by omega
  calc
    C.ZPage 0 p q = C.fil (p - 1) (p + q) ⊔ (C.filK p (p + q) ⊓ C.fil p (p + q)) := by
      rw [C.ZPage_def, h0]
    _ = C.fil (p - 1) (p + q) ⊔ C.fil p (p + q) := by
      rw [inf_eq_right.mpr (C.fil_le_filK p (p + q))]
    _ = C.fil p (p + q) :=
      sup_eq_right.mpr (C.mono (by omega : p - 1 ≤ p) (p + q))

/-- `B_{pq}^0 = F_{p-1} C_{p+q}` (Section 5). -/
theorem BPage_zero_eq (p q : ℤ) :
    C.BPage 0 p q = C.fil (p - 1) (p + q) := by
  have h0 : p + ((0 : ℕ) : ℤ) - 1 = p - 1 := by omega
  have hle : C.filI (p - 1) (p + q) ⊓ C.fil p (p + q) ≤ C.fil (p - 1) (p + q) :=
    inf_le_of_left_le (C.filI_le_fil (p - 1) (p + q))
  calc
    C.BPage 0 p q =
        C.fil (p - 1) (p + q) ⊔ (C.filI (p - 1) (p + q) ⊓ C.fil p (p + q)) := by
      rw [C.BPage_def, h0]
    _ = C.fil (p - 1) (p + q) := sup_eq_left.mpr hle

/-- Identification `E_{pq}^0 ≃ₗ[R] F_p C_{p+q} / F_{p-1} C_{p+q}` (Section 5). -/
noncomputable def ePageZeroEquiv (p q : ℤ) :
    C.EPage 0 p q ≃ₗ[R]
      ((↥(C.fil p (p + q))) ⧸
        ((C.fil (p - 1) (p + q)).comap (C.fil p (p + q)).subtype)) :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (C.ZPage_zero_eq p q))
    (by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.ofEq,
        Submodule.coe_subtype, C.BPage_zero_eq p q]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hx
        have hxZ : x.1 ∈ C.ZPage 0 p q := by
          rw [C.ZPage_zero_eq p q]
          exact C.mono (by omega : p - 1 ≤ p) (p + q) hx
        exact ⟨⟨x.1, hxZ⟩, hx, rfl⟩)

private lemma mem_XIsoOfEq_fil {n₁ n₂ : ℤ} (hn : n₁ = n₂) {p : ℤ} {y : C.complex.X n₁}
    (hy : y ∈ C.fil p n₁) :
    (C.complex.XIsoOfEq hn).hom.hom y ∈ C.fil p n₂ := by
  subst hn
  simpa [HomologicalComplex.XIsoOfEq_rfl] using hy

/-- The differential `F_p C_{p+q} / F_{p-1} C_{p+q} →ₗ[R] F_p C_{p+(q-1)} / F_{p-1} C_{p+(q-1)}`
induced directly by `d : C_{p+q} → C_{p+(q-1)}` (Section 5). -/
def gradedZeroDiff (p q : ℤ) :
    ((↥(C.fil p (p + q))) ⧸
      ((C.fil (p - 1) (p + q)).comap (C.fil p (p + q)).subtype)) →ₗ[R]
      ((↥(C.fil p (p + (q - 1)))) ⧸
        ((C.fil (p - 1) (p + (q - 1))).comap (C.fil p (p + (q - 1))).subtype)) :=
  let d' : C.complex.X (p + q) →ₗ[R] C.complex.X (p + (q - 1)) :=
    (C.complex.d (p + q) (p + (q - 1))).hom
  have hd' : d' = (C.complex.XIsoOfEq (by omega : p + q - 1 = p + (q - 1))).hom.hom.comp
      (C.d (p + q)) := by
    have h := ModuleCat.hom_ext_iff.mp
      (C.complex.d_comp_XIsoOfEq_hom (by omega : p + q - 1 = p + (q - 1)) (p + q))
    rw [C.d_def]
    exact h.symm
  Submodule.mapQ
    ((C.fil (p - 1) (p + q)).comap (C.fil p (p + q)).subtype)
    ((C.fil (p - 1) (p + (q - 1))).comap (C.fil p (p + (q - 1))).subtype)
    (d'.restrict fun x (hx : x ∈ C.fil p (p + q)) ↦ by
      rw [hd', LinearMap.comp_apply]
      have hmem : C.d (p + q) x ∈ (C.fil p (p + q)).map (C.d (p + q)) :=
        Submodule.mem_map_of_mem hx
      rw [C.map_d_fil p (p + q)] at hmem
      exact C.mem_XIsoOfEq_fil (by omega) (C.filI_le_fil p (p + q - 1) hmem))
    (by
      intro x hx
      rw [Submodule.mem_comap] at hx
      change d' x.1 ∈ C.fil (p - 1) (p + (q - 1))
      rw [hd', LinearMap.comp_apply]
      have hmem : C.d (p + q) x ∈ (C.fil (p - 1) (p + q)).map (C.d (p + q)) :=
        Submodule.mem_map_of_mem hx
      rw [C.map_d_fil (p - 1) (p + q)] at hmem
      exact C.mem_XIsoOfEq_fil (by omega) (C.filI_le_fil (p - 1) (p + q - 1) hmem))

/-- Under `ePageZeroEquiv`, the spectral sequence differential `d_{pq}^0` coincides with the
map `gradedZeroDiff p q` induced directly by `d` (Section 5). -/
theorem dPageZero_comm (p q : ℤ) (x : C.EPage 0 p q) :
    (C.ePageZeroEquiv p (q - 1))
        ((C.ePageIsoOfEq 0 (by omega : p - ((0 : ℕ) : ℤ) = p)
          (by omega : q + ((0 : ℕ) : ℤ) - 1 = q - 1)) (C.dPage 0 p q x)) =
      C.gradedZeroDiff p q (C.ePageZeroEquiv p q x) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨z, rfl⟩
  have hp0 : p - ((0 : ℕ) : ℤ) = p := by omega
  have hfil0 : C.fil (p - ((0 : ℕ) : ℤ)) = C.fil p := by rw [hp0]
  have hzFil : z.1 ∈ C.fil p (p + q) := C.ZPage_le_fil 0 p q z.2
  have hdzFil : C.d (p + q) z.1 ∈ C.fil p (p + q - 1) := by
    have hmem : C.d (p + q) z.1 ∈ (C.fil p (p + q)).map (C.d (p + q)) :=
      Submodule.mem_map_of_mem hzFil
    rw [C.map_d_fil p (p + q)] at hmem
    exact C.filI_le_fil p (p + q - 1) hmem
  have hz1 :
      (C.complex.XIsoOfEq
          (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))).hom.hom
        (C.d (p + q) z.1) ∈ C.ZPage 0 (p - ((0 : ℕ) : ℤ)) (q + ((0 : ℕ) : ℤ) - 1) := by
    rw [C.ZPage_zero_eq, hfil0]
    exact C.mem_XIsoOfEq_fil (by omega) hdzFil
  have hz2 :
      (C.complex.XIsoOfEq
          (by omega : (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1) = p + (q - 1))).hom.hom
        ((C.complex.XIsoOfEq
            (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))).hom.hom
          (C.d (p + q) z.1)) ∈ C.ZPage 0 p (q - 1) := by
    rw [C.ZPage_zero_eq]
    have hz1' :
        (C.complex.XIsoOfEq
            (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))).hom.hom
          (C.d (p + q) z.1) ∈ C.fil p ((p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1)) := by
      have hz1'' := hz1
      rw [C.ZPage_zero_eq, hfil0] at hz1''
      exact hz1''
    exact C.mem_XIsoOfEq_fil (by omega) hz1'
  rw [C.dPage_zero_apply_mk p q z hz1, C.ePageIsoOfEq_apply_mk 0 _ _ _ hz2]
  simp only [ePageZeroEquiv, gradedZeroDiff, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.ofEq, LinearMap.restrict_apply]
  apply Quotient.sound'
  rw [Submodule.quotientRel_def, Submodule.mem_comap]
  have h1 := ModuleCat.hom_ext_iff.mp
    (C.complex.XIsoOfEq_hom_comp_XIsoOfEq_hom
      (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))
      (by omega : (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1) = p + (q - 1)))
  have h2 := ModuleCat.hom_ext_iff.mp
    (C.complex.d_comp_XIsoOfEq_hom (by omega : p + q - 1 = p + (q - 1)) (p + q))
  have h3 :
      (C.complex.XIsoOfEq
          (by omega : (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1) = p + (q - 1))).hom.hom
        ((C.complex.XIsoOfEq
            (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))).hom.hom
          (C.d (p + q) z.1)) =
        (C.complex.d (p + q) (p + (q - 1))).hom z.1 := by
    have h1' := LinearMap.congr_fun h1 (C.d (p + q) z.1)
    have h2' := LinearMap.congr_fun h2 z.1
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← C.d_def] at h1' h2'
    exact h1'.trans h2'
  change (C.complex.XIsoOfEq
      (by omega : (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1) = p + (q - 1))).hom.hom
    ((C.complex.XIsoOfEq
        (by omega : p + q - 1 = (p - ((0 : ℕ) : ℤ)) + (q + ((0 : ℕ) : ℤ) - 1))).hom.hom
      (C.d (p + q) z.1)) -
    (C.complex.d (p + q) (p + (q - 1))).hom z.1 ∈ C.fil (p - 1) (p + (q - 1))
  rw [h3, sub_self]
  exact zero_mem _

end ConvergenceAndZeroPage

section ConcreteWitnessAndErrata

open CategoryTheory

private def twoStepObj (n : ℤ) : ModuleCat.{0} ℤ :=
  if n = 1 ∨ n = 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit

private def twoStepDiff (n : ℤ) : twoStepObj (n + 1) ⟶ twoStepObj n :=
  if hn : n = 0 then
    eqToHom (by simp [twoStepObj, hn]) ≫ 𝟙 (ModuleCat.of ℤ ℤ) ≫
      eqToHom (by simp [twoStepObj, hn])
  else 0

private lemma twoStepDiff_sq (n : ℤ) : twoStepDiff (n + 1) ≫ twoStepDiff n = 0 := by
  dsimp [twoStepDiff]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

/-- A non-degenerate two-term filtered chain complex over `ℤ`:
`C_1 = ℤ` in filtration degree `1`, `C_0 = ℤ` in filtration degree `0`, and
`d_1 = id : ℤ →ₗ[ℤ] ℤ`. -/
noncomputable def twoStepContractibleFilteredComplex : FilteredChainComplex.{0, 0} ℤ where
  complex := ChainComplex.of twoStepObj twoStepDiff twoStepDiff_sq
  fil p n :=
    if n = 1 then
      if 1 ≤ p then ⊤ else ⊥
    else if n = 0 then
      if 0 ≤ p then ⊤ else ⊥
    else ⊥
  mono {p₁ p₂} hp n := by
    dsimp
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  diff_mem p n := by
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    change (ChainComplex.of.d twoStepObj twoStepDiff (n + 1) n).hom x ∈ _
    by_cases hn : n = 0
    · subst hn
      dsimp at hx ⊢
      split_ifs at hx ⊢ with hp0 hp1 hp1'
      · trivial
      · trivial
      · omega
      · rw [Submodule.mem_bot] at hx
        subst hx
        exact zero_mem _
    · have hd0 : ChainComplex.of.d twoStepObj twoStepDiff (n + 1) n = 0 := by
        simp [ChainComplex.of.d, twoStepDiff, hn]
      rw [hd0]
      simp

theorem twoStepContractible_isExhaustive :
    twoStepContractibleFilteredComplex.IsExhaustive := by
  intro n
  rw [twoStepContractibleFilteredComplex.filPosInfty_def, eq_top_iff]
  intro x _
  by_cases hn1 : n = 1
  · refine Submodule.mem_iSup_of_mem 1 ?_
    suffices h : twoStepContractibleFilteredComplex.fil 1 n = ⊤ by
      rw [h]
      trivial
    dsimp [twoStepContractibleFilteredComplex]
    simp [hn1]
    rfl
  · by_cases hn0 : n = 0
    · refine Submodule.mem_iSup_of_mem 0 ?_
      suffices h : twoStepContractibleFilteredComplex.fil 0 n = ⊤ by
        rw [h]
        trivial
      dsimp [twoStepContractibleFilteredComplex]
      simp [hn0]
      rfl
    · have hObj : twoStepContractibleFilteredComplex.complex.X n = ModuleCat.of ℤ PUnit := by
        simp [twoStepContractibleFilteredComplex, ChainComplex.of, twoStepObj, hn1, hn0]
      have hx : x = 0 := by
        have hSub : Subsingleton (twoStepContractibleFilteredComplex.complex.X n) := by
          rw [hObj]
          exact inferInstanceAs (Subsingleton PUnit)
        exact Subsingleton.elim x 0
      rw [hx]
      exact zero_mem _

theorem twoStepContractible_isBoundedBelow :
    twoStepContractibleFilteredComplex.IsBoundedBelow := by
  intro n
  refine ⟨-1, ?_⟩
  dsimp [twoStepContractibleFilteredComplex]
  split_ifs <;> rfl

/-- Counterexample demonstrating that the swapped right-hand sides in Section 5 of
`arXiv:2002.06394v1` (`Z_{pq}^0 = F_{p-1} C_{p+q}` and `B_{pq}^0 = F_p C_{p+q}`) fail whenever
`F_{p-1} C_{p+q} ≠ F_p C_{p+q}`: on `twoStepContractibleFilteredComplex` at `(p, q) = (0, 0)`,
`Z_{0,0}^0 = F_0 C_0 = ⊤ ≠ ⊥ = F_{-1} C_0` and `B_{0,0}^0 = F_{-1} C_0 = ⊥ ≠ ⊤ = F_0 C_0`. -/
theorem section5_swapped_rhs_counterexample :
    twoStepContractibleFilteredComplex.ZPage 0 0 0 ≠
      twoStepContractibleFilteredComplex.fil (-1) (0 + 0) ∧
    twoStepContractibleFilteredComplex.BPage 0 0 0 ≠
      twoStepContractibleFilteredComplex.fil 0 (0 + 0) := by
  rw [twoStepContractibleFilteredComplex.ZPage_zero_eq 0 0,
    twoStepContractibleFilteredComplex.BPage_zero_eq 0 0]
  have hTop : twoStepContractibleFilteredComplex.fil 0 (0 + 0) = ⊤ := by
    dsimp [twoStepContractibleFilteredComplex]
    rfl
  have hBot : twoStepContractibleFilteredComplex.fil (-1) (0 + 0) = ⊥ := by
    dsimp [twoStepContractibleFilteredComplex]
    rfl
  rw [hTop, hBot]
  have hObj : twoStepContractibleFilteredComplex.complex.X (0 + 0) = ModuleCat.of ℤ ℤ := by
    simp [twoStepContractibleFilteredComplex, ChainComplex.of, twoStepObj]
  have hNe : (⊤ : Submodule ℤ (twoStepContractibleFilteredComplex.complex.X (0 + 0))) ≠ ⊥ := by
    intro h
    have hNontriv : Nontrivial (twoStepContractibleFilteredComplex.complex.X (0 + 0)) := by
      rw [hObj]
      exact inferInstanceAs (Nontrivial ℤ)
    obtain ⟨a, ha⟩ := exists_ne (0 : twoStepContractibleFilteredComplex.complex.X (0 + 0))
    have haTop : a ∈ (⊤ : Submodule ℤ (twoStepContractibleFilteredComplex.complex.X (0 + 0))) :=
      trivial
    rw [h, Submodule.mem_bot] at haTop
    exact ha haTop
  exact ⟨hNe, hNe.symm⟩

end ConcreteWitnessAndErrata

end FilteredChainComplex

end Papers.arxiv_2002_06394
