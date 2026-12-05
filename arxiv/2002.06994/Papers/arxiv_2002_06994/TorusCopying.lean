module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Separating Bohr denseness
from measurable recurrence", arXiv:2002.06994 (published in Discrete Analysis, 2021:9, 20pp,
DOI: 10.19086/da.26859), https://arxiv.org/abs/2002.06994. Original paper copyright (c) 2020-2021
John T. Griesmer, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2002_06994.BiasCells
public import Papers.arxiv_2002_06994.BohrNeighborhoods
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Torus Copying of $(\mathbb{Z}/N\mathbb{Z})^d$ Sets and Rohlin Towers for Torus Rotations

This module formalizes Sections 6 and 7 of John T. Griesmer, *Separating Bohr denseness from
measurable recurrence* (`arXiv:2002.06994`). Subsets of the finite group
$G_N^d = (\mathbb{Z}/N\mathbb{Z})^d$ are transferred into the $d$-torus
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (`UnitAddTorus (Fin d)`) by adding half-open coordinate
cubes $Q_{N, \varepsilon} = [\varepsilon, \frac{1}{N} - \varepsilon)^d$ to the image of the
canonical embedding $\phi : (\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{T}^d$. Near-invariance under
discrete Hamming balls $H_k \subseteq G_N^d$ lifts to near-invariance under approximate Hamming
balls $\mathrm{Hamm}(k, \eta) \subseteq \mathbb{T}^d$. Combining the prime-$p$ bias-cell tiling of
Section 5 with Baire-category density of independent torus frequencies yields Rohlin-tower bases on
$\mathbb{T}^d$ that remain inside a disjointness-preserving measurable envelope along a
Bohr-Hamming ball.

## Main declarations

- `zmodToTorus`, `zmodToTorus_def`, `zmodToTorus_apply`,
  `zmodToTorus_injective`: canonical additive embedding
  $\phi : (\mathbb{Z}/N\mathbb{Z})^d \to+ \mathbb{T}^d$ sending $(x_1, \dots, x_d)$ to
  $(x_1 / N, \dots, x_d / N)$.
- `torusCube`, `torusCube_def`, `mem_torusCube_iff`,
  `measurableSet_torusCube`: half-open cubes
  $Q_{N, \varepsilon} = [\varepsilon, \frac{1}{N} - \varepsilon)^d \subseteq \mathbb{T}^d$.
- `copiedTorusSet`, `copiedTorusSet_def`, `mem_copiedTorusSet_iff`,
  `measurableSet_copiedTorusSet`, `copiedTorusSet_mono`,
  `copiedTorusSet_add_nsmul_one`, `copiedTorusSet_univ_zero`: copied torus sets
  $A^{\square}_\varepsilon = \phi(A) + Q_{N, \varepsilon}$ and tiling of $\mathbb{T}^d$ at
  $\varepsilon = 0$.
- `copiedTorusSet_inter`, `pairwiseDisjoint_copiedTorusSet`,
  `measureReal_copiedTorusSet`, `measureReal_copiedTorusSet_eq_max`,
  `measureReal_copiedTorusSet_zero`,
  `tendsto_measureReal_copiedTorusSet_nhdsWithin_zero`,
  `copiedTorusSet_add_singleton_subset`: intersection preservation, pairwise disjointness
  transfer, Haar measure formulas and right-continuity at $\varepsilon = 0$, and norm-controlled
  translation containment for $A^{\square}_\varepsilon$.
- `approxHammingBall`, `approxHammingBall_def`,
  `mem_approxHammingBall_iff`, `zero_mem_approxHammingBall`,
  `mem_bohrHammingBall_iff_zsmul_mem_approxHammingBall`: approximate Hamming balls
  $\mathrm{Hamm}(k, \varepsilon) \subseteq \mathbb{T}^d$ and their bridge to Bohr-Hamming balls.
- `copiedTorusSet_add_approxHammingBall_subset`,
  `closure_copiedTorusSet_add_approxHammingBall_subset`: open and closed containment of
  $A^{\square}_\varepsilon + \mathrm{Hamm}(k, \eta)$ inside $(A + H_k)^{\square}_0$.
- `dense_isIndependentElem_torus`, `exists_torusTile`: topological density of
  independent elements in $\mathbb{T}^d$ and construction of high-measure Rohlin-tower tiles on
  $\mathbb{T}^d$ stable under translation along a Bohr-Hamming ball.

## Source correspondence

In `griesmer2021.tex` (`arXiv:2002.06994v3`, published in
*Discrete Analysis*, 2021:9, 20pp):

- §6 (`\label{sec:Copying}`, lines 575–584): `zmodToTorus` ($\phi$), `torusCube`
  ($Q_{N, \varepsilon}$), `copiedTorusSet` ($A^{\square}_\varepsilon$),
  `copiedTorusSet_add_nsmul_one`, and `copiedTorusSet_univ_zero`
  ($\mathbb{T}^d = \phi(G_N^d) + Q_{N, 0}$).
- Lemma 6.1 (`\label{lem:CopyBasic}`, lines 588–601):
  - (i) `copiedTorusSet_inter` and `pairwiseDisjoint_copiedTorusSet`,
  - (ii) `measureReal_copiedTorusSet`, `measureReal_copiedTorusSet_eq_max`, and
    boundary witness `measureReal_copiedTorusSet_singleton_zero_ne`,
  - (iii) `measureReal_copiedTorusSet_zero` and
    `tendsto_measureReal_copiedTorusSet_nhdsWithin_zero`,
  - (iv) `copiedTorusSet_add_singleton_subset`.
- Definition 6.2 (`\label{def:ApproxHamm}`, lines 610–616): `approxHammingBall`
  ($\mathrm{Hamm}(k, \varepsilon)$), `zero_mem_approxHammingBall`, and
  `mem_bohrHammingBall_iff_zsmul_mem_approxHammingBall`.
- Lemma 6.3 (`\label{lem:HammingToApproximateHamming}`, lines 620–627):
  - (i) `copiedTorusSet_add_approxHammingBall_subset`,
  - (ii) `closure_copiedTorusSet_add_approxHammingBall_subset`.
- §7 (`\label{sec:RohlinTowers}`, lines 646–694) & Lemma 7.1 (`\label{lem:TileT}`,
  lines 656–661): `dense_isIndependentElem_torus` and `exists_torusTile`.

## Formalization notes

- **Large-$\varepsilon$ boundary regime in Lemma 6.1(ii) (`\label{lem:CopyBasic}`, lines 588–601)**:
  Lemma 6.1(ii) writes $\mu(A^{\square}_\varepsilon) = |A|(\frac{1}{N} - 2\varepsilon)^d$ for
  $\varepsilon \ge 0$ without explicitly stating $2\varepsilon \le \frac{1}{N}$. When
  $2\varepsilon > \frac{1}{N}$ (for instance $N = 2$, $d = 1$, $A = \{0\}$, $\varepsilon = 1$; see
  `measureReal_copiedTorusSet_singleton_zero_ne`), the half-open interval
  $[\varepsilon, \frac{1}{N} - \varepsilon)$ is empty, so
  $\mu(A^{\square}_\varepsilon) = 0 \ne |A|(\frac{1}{N} - 2\varepsilon)^d$. We provide both
  the domain-restricted identity under $0 \le \varepsilon$ and $2\varepsilon \le \frac{1}{N}$
  (`measureReal_copiedTorusSet`) and the unconditional clamped identity
  $|A| \max(0, \frac{1}{N} - 2\varepsilon)^d$ valid for all $\varepsilon \ge 0$
  (`measureReal_copiedTorusSet_eq_max`). Only the small-$\varepsilon$ regime
  ($\varepsilon \to 0^+$) is invoked in Lemma 6.1(iii) and Lemma 7.1.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped Pointwise

namespace Papers.arxiv_2002_06994

open Dynamics

/-! ### Copying Homomorphism, Half-Open Cubes, and Copied Torus Sets -/

section CopyingDefs

/-- Canonical additive homomorphism $\phi : (\mathbb{Z}/N\mathbb{Z})^d \to+ \mathbb{T}^d$ sending
$(x_1, \dots, x_d)$ to $(x_1 / N, \dots, x_d / N) \pmod{1}$. -/
noncomputable def zmodToTorus {N d : ℕ} [NeZero N] :
    (Fin d → ZMod N) →+ UnitAddTorus (Fin d) :=
  AddMonoidHom.pi fun j : Fin d ↦
    (ZMod.toAddCircle (N := N)).comp (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ZMod N) j)

/-- Definitional formula for `zmodToTorus`. -/
theorem zmodToTorus_def {N d : ℕ} [NeZero N] :
    (zmodToTorus (N := N) (d := d)) =
      AddMonoidHom.pi fun j : Fin d ↦
        (ZMod.toAddCircle (N := N)).comp (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ZMod N) j) := rfl

/-- Coordinatewise evaluation of `zmodToTorus`. -/
@[simp, grind =]
theorem zmodToTorus_apply {N d : ℕ} [NeZero N] (x : Fin d → ZMod N) (j : Fin d) :
    zmodToTorus x j = ZMod.toAddCircle (x j) := rfl

/-- `zmodToTorus` is injective for nonzero modulus `N`. -/
theorem zmodToTorus_injective {N d : ℕ} [NeZero N] :
    Injective (zmodToTorus (N := N) (d := d)) := fun _ _ hxy ↦
  funext fun j ↦ ZMod.toAddCircle_injective N (by simpa using congr_fun hxy j)

/-- Half-open coordinate cube
$Q_{N, \varepsilon} = [\varepsilon, \frac{1}{N} - \varepsilon)^d \subseteq \mathbb{T}^d$ defined via
the canonical representative in $[0, 1)$ on each circle factor. -/
def torusCube (N d : ℕ) (ε : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∀ j : Fin d, unitAddCircleRep (x j) ∈ Set.Ico ε (1 / (N : ℝ) - ε)}

/-- Definitional formula for `torusCube`. -/
theorem torusCube_def (N d : ℕ) (ε : ℝ) :
    torusCube N d ε =
      {x | ∀ j : Fin d, unitAddCircleRep (x j) ∈ Set.Ico ε (1 / (N : ℝ) - ε)} := rfl

/-- Membership characterization for `torusCube`. -/
@[simp, grind =]
theorem mem_torusCube_iff {N d : ℕ} {ε : ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ torusCube N d ε ↔
      ∀ j : Fin d, unitAddCircleRep (x j) ∈ Set.Ico ε (1 / (N : ℝ) - ε) := Iff.rfl

private lemma setOf_unitAddCircleRep_mem_Ico_eq_image (a b : ℝ) :
    {x : UnitAddCircle | unitAddCircleRep x ∈ Set.Ico a b} =
      ((↑) : ℝ → UnitAddCircle) '' Set.Ico (max a 0) (min b 1) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_image, max_le_iff, lt_min_iff]
  constructor
  · intro hx
    refine ⟨unitAddCircleRep x,
      ⟨⟨hx.1, unitAddCircleRep_nonneg x⟩, ⟨hx.2, unitAddCircleRep_lt_one x⟩⟩,
      coe_unitAddCircleRep x⟩
  · rintro ⟨r, ⟨⟨hra, hr0⟩, ⟨hrb, hr1⟩⟩, rfl⟩
    rw [unitAddCircleRep_coe_of_mem_Ico ⟨hr0, hr1⟩]
    exact ⟨hra, hrb⟩

private lemma Ico_eq_insert_Ioo {u v : ℝ} (huv : u < v) :
    Set.Ico u v = insert u (Set.Ioo u v) := by
  ext r
  simp only [Set.mem_Ico, Set.mem_insert_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hur, hrv⟩
    rcases eq_or_lt_of_le hur with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hlt, hrv⟩
  · rintro (rfl | ⟨hur, hrv⟩)
    · exact ⟨le_rfl, huv⟩
    · exact ⟨hur.le, hrv⟩

private lemma one_div_natCast_le_one {N : ℕ} [NeZero N] : 1 / (N : ℝ) ≤ 1 := by
  have hN_pos : 0 < N := NeZero.pos N
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  rw [div_le_one hNR_pos]
  exact_mod_cast Nat.succ_le_of_lt hN_pos

private lemma measurableSet_setOf_unitAddCircleRep_mem_Ico (a b : ℝ) :
    MeasurableSet {x : UnitAddCircle | unitAddCircleRep x ∈ Set.Ico a b} := by
  rw [setOf_unitAddCircleRep_mem_Ico_eq_image]
  set u := max a 0
  set v := min b 1
  by_cases huv : u < v
  · rw [Ico_eq_insert_Ioo huv, Set.image_insert_eq]
    have hopen : IsOpen (((↑) : ℝ → UnitAddCircle) '' Set.Ioo u v) :=
      QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo
    exact hopen.measurableSet.insert (u : UnitAddCircle)
  · rw [Set.Ico_eq_empty huv, Set.image_empty]
    exact MeasurableSet.empty

private lemma torusCube_eq_univ_pi (N d : ℕ) (ε : ℝ) :
    torusCube N d ε =
      Set.univ.pi fun _ : Fin d ↦
        {x : UnitAddCircle | unitAddCircleRep x ∈ Set.Ico ε (1 / (N : ℝ) - ε)} := by
  ext x; simp

/-- Every half-open torus cube `torusCube N d ε` is Borel measurable in `UnitAddTorus (Fin d)`. -/
theorem measurableSet_torusCube (N d : ℕ) (ε : ℝ) :
    MeasurableSet (torusCube N d ε) := by
  rw [torusCube_eq_univ_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_setOf_unitAddCircleRep_mem_Ico _ _

private lemma torusCube_anti {N d : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    torusCube N d ε₂ ⊆ torusCube N d ε₁ :=
  fun _ hx j ↦ ⟨hε.trans (hx j).1, (hx j).2.trans_le (by linarith)⟩

/-- The copied torus set $A^{\square}_\varepsilon = \phi(A) + Q_{N, \varepsilon} \subseteq
\mathbb{T}^d$ associated to $A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$ at margin $\varepsilon$. -/
noncomputable def copiedTorusSet {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N)) (ε : ℝ) :
    Set (UnitAddTorus (Fin d)) :=
  zmodToTorus '' A + torusCube N d ε

/-- Definitional formula for `copiedTorusSet`. -/
theorem copiedTorusSet_def {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N)) (ε : ℝ) :
    copiedTorusSet A ε = zmodToTorus '' A + torusCube N d ε := rfl

/-- Membership characterization for `copiedTorusSet`. -/
theorem mem_copiedTorusSet_iff {N d : ℕ} [NeZero N] {A : Set (Fin d → ZMod N)} {ε : ℝ}
    {x : UnitAddTorus (Fin d)} :
    x ∈ copiedTorusSet A ε ↔
      ∃ a ∈ A, ∃ q ∈ torusCube N d ε, zmodToTorus a + q = x := by
  simp only [copiedTorusSet_def, Set.mem_add, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨zmodToTorus a, ⟨a, ha, rfl⟩, q, hq, rfl⟩

private lemma copiedTorusSet_eq_biUnion {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N)) (ε : ℝ) :
    copiedTorusSet A ε = ⋃ a ∈ A, ({zmodToTorus a} + torusCube N d ε) := by
  ext x
  simp only [mem_copiedTorusSet_iff, Set.mem_iUnion, exists_prop, Set.mem_add,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, zmodToTorus a, rfl, q, hq, rfl⟩
  · rintro ⟨a, ha, _, rfl, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩

private lemma measurableSet_singleton_add_torusCube {N d : ℕ} (y : UnitAddTorus (Fin d)) (ε : ℝ) :
    MeasurableSet ({y} + torusCube N d ε) := by
  rw [Set.singleton_add]
  have hpre : (y + ·) '' torusCube N d ε = (fun x ↦ -y + x) ⁻¹' torusCube N d ε := by
    ext x; simp [add_comm]
  rw [hpre]
  exact (measurable_const.add measurable_id) (measurableSet_torusCube N d ε)

/-- Every copied torus set `copiedTorusSet A ε` is Borel measurable in `UnitAddTorus (Fin d)`. -/
theorem measurableSet_copiedTorusSet {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N)) (ε : ℝ) :
    MeasurableSet (copiedTorusSet A ε) := by
  rw [copiedTorusSet_eq_biUnion]
  exact A.toFinite.measurableSet_biUnion fun a _ ↦
    measurableSet_singleton_add_torusCube (zmodToTorus a) ε

/-- Monotonicity of `copiedTorusSet A ε` in the subset `A`. -/
theorem copiedTorusSet_mono {N d : ℕ} [NeZero N] {A B : Set (Fin d → ZMod N)} (hAB : A ⊆ B)
    (ε : ℝ) : copiedTorusSet A ε ⊆ copiedTorusSet B ε :=
  Set.add_subset_add_right (Set.image_mono hAB)

/-- Translating $A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$ by $n\mathbf{1}$ shifts
$A^{\square}_\varepsilon$ by $n\phi(\mathbf{1})$. -/
theorem copiedTorusSet_add_nsmul_one {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N)) (n : ℕ)
    (ε : ℝ) :
    copiedTorusSet (A + {n • (1 : Fin d → ZMod N)}) ε =
      copiedTorusSet A ε + {n • zmodToTorus (1 : Fin d → ZMod N)} := by
  ext x
  simp only [mem_copiedTorusSet_iff, Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, _, rfl, rfl⟩, q, hq, rfl⟩
    refine ⟨zmodToTorus a + q, ⟨a, ha, q, hq, rfl⟩, n • zmodToTorus 1, rfl, ?_⟩
    rw [map_add, map_nsmul]
    abel
  · rintro ⟨_, ⟨a, ha, q, hq, rfl⟩, _, rfl, rfl⟩
    refine ⟨a + n • 1, ⟨a, ha, n • 1, rfl, rfl⟩, q, hq, ?_⟩
    rw [map_add, map_nsmul]
    abel

/-- Floor-cube decomposition of any point $x \in \mathbb{T}^d$ modulo $\frac{1}{N}$: there exist
$h \in (\mathbb{Z}/N\mathbb{Z})^d$ and $q \in Q_{N, 0}$ with $x = \phi(h) + q$ such that
$h_j = 0$ if and only if the canonical representative of $x_j$ lies in $[0, \frac{1}{N})$. -/
private lemma exists_zmodToTorus_add_mem_torusCube_zero {N d : ℕ} [NeZero N]
    (x : UnitAddTorus (Fin d)) :
    ∃ (h : Fin d → ZMod N) (q : UnitAddTorus (Fin d)),
      q ∈ torusCube N d 0 ∧
      zmodToTorus h + q = x ∧
      ∀ j : Fin d, h j = 0 ↔ unitAddCircleRep (x j) < 1 / (N : ℝ) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1N_le : 1 / (N : ℝ) ≤ 1 := one_div_natCast_le_one (N := N)
  let m : Fin d → ℕ := fun j ↦ ⌊(N : ℝ) * unitAddCircleRep (x j)⌋₊
  have hm_nonneg : ∀ j : Fin d, 0 ≤ (N : ℝ) * unitAddCircleRep (x j) :=
    fun j ↦ mul_nonneg hNR_pos.le (unitAddCircleRep_nonneg (x j))
  have hm_lt : ∀ j : Fin d, m j < N := fun j ↦ by
    rw [Nat.floor_lt (hm_nonneg j)]
    calc
      (N : ℝ) * unitAddCircleRep (x j) < (N : ℝ) * 1 :=
        mul_lt_mul_of_pos_left (unitAddCircleRep_lt_one (x j)) hNR_pos
      _ = (N : ℝ) := mul_one _
  let h : Fin d → ZMod N := fun j ↦ (m j : ZMod N)
  let r : Fin d → ℝ := fun j ↦ unitAddCircleRep (x j) - (m j : ℝ) / (N : ℝ)
  have hr_Ico_N : ∀ j : Fin d, r j ∈ Set.Ico (0 : ℝ) (1 / (N : ℝ)) := fun j ↦ by
    have hle : (m j : ℝ) ≤ (N : ℝ) * unitAddCircleRep (x j) := Nat.floor_le (hm_nonneg j)
    have hlt : (N : ℝ) * unitAddCircleRep (x j) < (m j : ℝ) + 1 :=
      Nat.lt_floor_add_one ((N : ℝ) * unitAddCircleRep (x j))
    refine ⟨by dsimp [r]; rw [sub_nonneg, div_le_iff₀ hNR_pos, mul_comm]; exact hle,
      by dsimp [r]; rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hNR_pos, mul_comm]; exact hlt⟩
  let q : UnitAddTorus (Fin d) := fun j ↦ (r j : UnitAddCircle)
  have hq_rep : ∀ j : Fin d, unitAddCircleRep (q j) = r j := fun j ↦
    unitAddCircleRep_coe_of_mem_Ico ⟨(hr_Ico_N j).1, (hr_Ico_N j).2.trans_le h1N_le⟩
  refine ⟨h, q, fun j ↦ by rw [hq_rep j, sub_zero]; exact hr_Ico_N j, ?_, fun j ↦ ?_⟩
  · ext j
    simp only [Pi.add_apply, zmodToTorus_apply, h, q, ZMod.toAddCircle_natCast]
    rw [← QuotientAddGroup.mk_add]
    change (((m j : ℝ) / (N : ℝ) + r j : ℝ) : UnitAddCircle) = x j
    rw [add_sub_cancel, coe_unitAddCircleRep]
  · rw [← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (hm_lt j), Nat.floor_eq_zero,
      lt_div_iff₀ hNR_pos, mul_comm]

/-- At margin $\varepsilon = 0$, the translates of $Q_{N, 0}$ by $\phi((\mathbb{Z}/N\mathbb{Z})^d)$
tile $\mathbb{T}^d$. -/
theorem copiedTorusSet_univ_zero (N d : ℕ) [NeZero N] :
    copiedTorusSet (Set.univ : Set (Fin d → ZMod N)) 0 = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, mem_copiedTorusSet_iff]
  obtain ⟨h, q, hq, hxq, _⟩ := exists_zmodToTorus_add_mem_torusCube_zero (N := N) x
  exact ⟨h, trivial, q, hq, hxq⟩

end CopyingDefs

/-! ### Disjointness, Haar Measure, and Small-Shift Properties of Copied Sets -/

section CopyBasic

private lemma eq_of_zmodToTorus_add_mem_torusCube_eq {N d : ℕ} [NeZero N]
    {a b : Fin d → ZMod N} {q₁ q₂ : UnitAddTorus (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    (hq₁ : q₁ ∈ torusCube N d ε) (hq₂ : q₂ ∈ torusCube N d ε)
    (heq : zmodToTorus a + q₁ = zmodToTorus b + q₂) : a = b := by
  have hN_pos : 0 < N := NeZero.pos N
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  ext j
  apply ZMod.val_injective N
  set k₁ := (a j).val
  set k₂ := (b j).val
  set r₁ := unitAddCircleRep (q₁ j)
  set r₂ := unitAddCircleRep (q₂ j)
  have hr₁ : 0 ≤ r₁ ∧ r₁ < 1 / (N : ℝ) :=
    ⟨hε.trans (hq₁ j).1, (hq₁ j).2.trans_le (sub_le_self _ hε)⟩
  have hr₂ : 0 ≤ r₂ ∧ r₂ < 1 / (N : ℝ) :=
    ⟨hε.trans (hq₂ j).1, (hq₂ j).2.trans_le (sub_le_self _ hε)⟩
  have hu_mem : ∀ k : ℕ, k < N → ∀ r : ℝ, 0 ≤ r ∧ r < 1 / (N : ℝ) →
      (k : ℝ) / (N : ℝ) + r ∈ Set.Ico (0 : ℝ) 1 := by
    intro k hk r hr
    have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have hdiv1 : ((k : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hNR_pos).mpr hk1
    refine ⟨add_nonneg (div_nonneg (Nat.cast_nonneg k) hNR_pos.le) hr.1, ?_⟩
    calc
      (k : ℝ) / (N : ℝ) + r < (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by linarith [hr.2]
      _ = ((k : ℝ) + 1) / (N : ℝ) := (add_div _ _ _).symm
      _ ≤ 1 := hdiv1
  have hu₁ := hu_mem k₁ (ZMod.val_lt (a j)) r₁ hr₁
  have hu₂ := hu_mem k₂ (ZMod.val_lt (b j)) r₂ hr₂
  have hcircle : (((k₁ : ℝ) / (N : ℝ) + r₁ : ℝ) : UnitAddCircle) =
      (((k₂ : ℝ) / (N : ℝ) + r₂ : ℝ) : UnitAddCircle) := by
    have hj := congr_fun heq j
    simp only [Pi.add_apply, zmodToTorus_apply, ZMod.toAddCircle_apply] at hj
    conv_lhs at hj => rw [← coe_unitAddCircleRep (q₁ j)]
    conv_rhs at hj => rw [← coe_unitAddCircleRep (q₂ j)]
    exact hj
  have hreal : (k₁ : ℝ) / (N : ℝ) + r₁ = (k₂ : ℝ) / (N : ℝ) + r₂ := by
    calc
      (k₁ : ℝ) / (N : ℝ) + r₁
        = unitAddCircleRep (((k₁ : ℝ) / (N : ℝ) + r₁ : ℝ) : UnitAddCircle) :=
          (unitAddCircleRep_coe_of_mem_Ico hu₁).symm
      _ = unitAddCircleRep (((k₂ : ℝ) / (N : ℝ) + r₂ : ℝ) : UnitAddCircle) := by rw [hcircle]
      _ = (k₂ : ℝ) / (N : ℝ) + r₂ := unitAddCircleRep_coe_of_mem_Ico hu₂
  have hmul : (k₁ : ℝ) + (N : ℝ) * r₁ = (k₂ : ℝ) + (N : ℝ) * r₂ := by
    have h := congr_arg ((N : ℝ) * ·) hreal
    have hNR_ne : (N : ℝ) ≠ 0 := hNR_pos.ne'
    field_simp [hNR_ne] at h
    linarith
  have hNr₁ : 0 ≤ (N : ℝ) * r₁ ∧ (N : ℝ) * r₁ < 1 :=
    ⟨mul_nonneg hNR_pos.le hr₁.1, by
      calc
        (N : ℝ) * r₁ < (N : ℝ) * (1 / (N : ℝ)) := mul_lt_mul_of_pos_left hr₁.2 hNR_pos
        _ = 1 := mul_one_div_cancel hNR_pos.ne'⟩
  have hNr₂ : 0 ≤ (N : ℝ) * r₂ ∧ (N : ℝ) * r₂ < 1 :=
    ⟨mul_nonneg hNR_pos.le hr₂.1, by
      calc
        (N : ℝ) * r₂ < (N : ℝ) * (1 / (N : ℝ)) := mul_lt_mul_of_pos_left hr₂.2 hNR_pos
        _ = 1 := mul_one_div_cancel hNR_pos.ne'⟩
  have hk₁₂ : k₁ < k₂ + 1 := by
    have hR : (k₁ : ℝ) < ((k₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hR
  have hk₂₁ : k₂ < k₁ + 1 := by
    have hR : (k₂ : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hR
  omega

/-- Copying from $(\mathbb{Z}/N\mathbb{Z})^d$ to $\mathbb{T}^d$ commutes with binary intersection
for every nonnegative margin $0 \le \varepsilon$. -/
theorem copiedTorusSet_inter {N d : ℕ} [NeZero N] (A B : Set (Fin d → ZMod N)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    copiedTorusSet (A ∩ B) ε = copiedTorusSet A ε ∩ copiedTorusSet B ε := by
  refine Subset.antisymm
    (subset_inter (copiedTorusSet_mono inter_subset_left ε)
      (copiedTorusSet_mono inter_subset_right ε)) ?_
  intro x ⟨hxA, hxB⟩
  obtain ⟨a, ha, q₁, hq₁, rfl⟩ := mem_copiedTorusSet_iff.mp hxA
  obtain ⟨b, hb, q₂, hq₂, hbeq⟩ := mem_copiedTorusSet_iff.mp hxB
  have hab : a = b := eq_of_zmodToTorus_add_mem_torusCube_eq hε hq₁ hq₂ hbeq.symm
  exact mem_copiedTorusSet_iff.mpr ⟨a, ⟨ha, hab ▸ hb⟩, q₁, hq₁, rfl⟩

/-- Pairwise disjointness of subsets of $(\mathbb{Z}/N\mathbb{Z})^d$ transfers to pairwise
disjointness of their copied torus sets for any $0 \le \varepsilon$. -/
theorem pairwiseDisjoint_copiedTorusSet {ι : Type*} {N d : ℕ} [NeZero N] {I : Set ι}
    {f : ι → Set (Fin d → ZMod N)} (hf : I.PairwiseDisjoint f) {ε : ℝ} (hε : 0 ≤ ε) :
    I.PairwiseDisjoint (fun i ↦ copiedTorusSet (f i) ε) := by
  intro i hi j hj hij
  change Disjoint _ _
  rw [Set.disjoint_iff_inter_eq_empty, ← copiedTorusSet_inter (f i) (f j) hε,
    Set.disjoint_iff_inter_eq_empty.mp (hf hi hj hij), copiedTorusSet_def, Set.image_empty,
    Set.empty_add]

private lemma volume_setOf_unitAddCircleRep_mem_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume : Measure UnitAddCircle) {x : UnitAddCircle | unitAddCircleRep x ∈ Set.Ico a b} =
      ENNReal.ofReal (b - a) := by
  rw [setOf_unitAddCircleRep_mem_Ico_eq_image, max_eq_left ha, min_eq_left hb]
  by_cases hab : a < b
  · let U₀ : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b
    have hU₀_open : IsOpen U₀ :=
      QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo
    have hsingle : (volume : Measure UnitAddCircle) {(a : UnitAddCircle)} = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      calc
        (volume : Measure UnitAddCircle) {(a : UnitAddCircle)}
          ≤ (volume : Measure UnitAddCircle) (Metric.closedBall (a : UnitAddCircle) 0) :=
            measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self le_rfl))
        _ = 0 := by rw [AddCircle.volume_closedBall]; simp
    have hinsert : (volume : Measure UnitAddCircle) (insert (a : UnitAddCircle) U₀) =
        (volume : Measure UnitAddCircle) U₀ := by
      refine le_antisymm ?_ (measure_mono (Set.subset_insert _ _))
      calc
        (volume : Measure UnitAddCircle) (insert (a : UnitAddCircle) U₀)
          = (volume : Measure UnitAddCircle) ({(a : UnitAddCircle)} ∪ U₀) := by rw [Set.insert_eq]
        _ ≤ (volume : Measure UnitAddCircle) {(a : UnitAddCircle)} +
              (volume : Measure UnitAddCircle) U₀ := measure_union_le _ _
        _ = (volume : Measure UnitAddCircle) U₀ := by rw [hsingle, zero_add]
    have hpre : (((↑) : ℝ → UnitAddCircle) ⁻¹' U₀) ∩ Set.Ioc 0 (0 + 1) = Set.Ioo a b := by
      ext x
      simp only [U₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Ioo, Set.mem_Ioc,
        zero_add]
      constructor
      · rintro ⟨⟨y, ⟨hya, hyb⟩, hyx⟩, hx0, hx1⟩
        have hy_mem : y ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨by linarith, by linarith⟩
        have hx_mem : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hx0, by linarith⟩
        have hyeq : y = x := by
          have heq := congr_arg (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) hyx
          simpa only [Function.comp_apply, AddCircle.equivIoc_coe_eq hy_mem,
            AddCircle.equivIoc_coe_eq hx_mem] using heq
        exact ⟨hyeq ▸ hya, hyeq ▸ hyb⟩
      · rintro ⟨hxa, hxb⟩
        exact ⟨⟨x, ⟨hxa, hxb⟩, rfl⟩, by linarith, by linarith⟩
    rw [Ico_eq_insert_Ioo hab, Set.image_insert_eq, hinsert,
      AddCircle.add_projection_respects_measure (1 : ℝ) 0 hU₀_open.measurableSet, hpre,
      Real.volume_Ioo]
  · rw [Set.Ico_eq_empty hab, Set.image_empty, measure_empty,
      ENNReal.ofReal_eq_zero.mpr (by linarith)]

private lemma volume_torusCube {N d : ℕ} [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure (UnitAddTorus (Fin d))) (torusCube N d ε) =
      ENNReal.ofReal (1 / (N : ℝ) - 2 * ε) ^ d := by
  have h1N_le : 1 / (N : ℝ) ≤ 1 := one_div_natCast_le_one (N := N)
  have hb_le : 1 / (N : ℝ) - ε ≤ 1 := by linarith
  have hsub : 1 / (N : ℝ) - ε - ε = 1 / (N : ℝ) - 2 * ε := by ring
  rw [torusCube_eq_univ_pi, volume_pi, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [volume_setOf_unitAddCircleRep_mem_Ico hε hb_le, hsub]

/-- For any $A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$ and $0 \le \varepsilon$, the Haar probability
measure of $A^{\square}_\varepsilon$ equals
$|A| \max(0, \frac{1}{N} - 2\varepsilon)^d$. -/
theorem measureReal_copiedTorusSet_eq_max {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure (UnitAddTorus (Fin d))).real (copiedTorusSet A ε) =
      (A.ncard : ℝ) * (max 0 (1 / (N : ℝ) - 2 * ε)) ^ d := by
  classical
  let F : Finset (Fin d → ZMod N) := A.toFinite.toFinset
  have hF_card : F.card = A.ncard := (Set.ncard_eq_toFinset_card A A.toFinite).symm
  have hdisj : (F : Set (Fin d → ZMod N)).PairwiseDisjoint
      (fun a ↦ {zmodToTorus a} + torusCube N d ε) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl, q₁, hq₁, rfl⟩ ⟨_, rfl, q₂, hq₂, hbeq⟩
    exact hab (eq_of_zmodToTorus_add_mem_torusCube_eq hε hq₁ hq₂ hbeq.symm)
  have hunion : copiedTorusSet A ε = ⋃ a ∈ F, ({zmodToTorus a} + torusCube N d ε) := by
    simpa [F] using copiedTorusSet_eq_biUnion A ε
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) (copiedTorusSet A ε) =
      (A.ncard : ENNReal) * ENNReal.ofReal (1 / (N : ℝ) - 2 * ε) ^ d := by
    rw [hunion, measure_biUnion_finset hdisj
      (fun a _ ↦ measurableSet_singleton_add_torusCube (zmodToTorus a) ε)]
    simp only [Set.singleton_add, image_add_left, measure_preimage_add, Finset.sum_const,
      nsmul_eq_mul, hF_card]
    rw [volume_torusCube hε]
  rw [Measure.real_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal', max_comm]

/-- When $0 \le \varepsilon$ and $2\varepsilon \le \frac{1}{N}$, the Haar probability measure of
$A^{\square}_\varepsilon$ equals $|A|(\frac{1}{N} - 2\varepsilon)^d$. -/
theorem measureReal_copiedTorusSet {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N))
    {ε : ℝ} (hε : 0 ≤ ε) (hεN : 2 * ε ≤ 1 / (N : ℝ)) :
    (volume : Measure (UnitAddTorus (Fin d))).real (copiedTorusSet A ε) =
      (A.ncard : ℝ) * (1 / (N : ℝ) - 2 * ε) ^ d := by
  rw [measureReal_copiedTorusSet_eq_max A hε, max_eq_right (by linarith)]

/-- Boundary witness showing that the upper bound $2\varepsilon \le \frac{1}{N}$ cannot be omitted
from `measureReal_copiedTorusSet`: at $N = 2$, $d = 1$, $A = \{0\}$, and
$\varepsilon = 1$, the copied torus set is empty and has measure $0 \ne |A|(\frac{1}{2} - 2)^1$. -/
theorem measureReal_copiedTorusSet_singleton_zero_ne :
    (volume : Measure (UnitAddTorus (Fin 1))).real
        (copiedTorusSet {(0 : Fin 1 → ZMod 2)} 1) = 0 ∧
      (volume : Measure (UnitAddTorus (Fin 1))).real
          (copiedTorusSet {(0 : Fin 1 → ZMod 2)} 1) ≠
        (({(0 : Fin 1 → ZMod 2)} : Set (Fin 1 → ZMod 2)).ncard : ℝ) *
          (1 / (2 : ℝ) - 2 * 1) ^ 1 := by
  have hzero : (volume : Measure (UnitAddTorus (Fin 1))).real
      (copiedTorusSet {(0 : Fin 1 → ZMod 2)} 1) = 0 := by
    rw [measureReal_copiedTorusSet_eq_max _ (by norm_num : (0 : ℝ) ≤ 1), Set.ncard_singleton]
    push_cast
    rw [max_eq_left (by norm_num : (1 : ℝ) / 2 - 2 * 1 ≤ 0)]
    norm_num
  refine ⟨hzero, ?_⟩
  rw [hzero, Set.ncard_singleton]
  norm_num

/-- At margin $\varepsilon = 0$, the Haar probability measure of $A^{\square}_0$ equals
$|A| N^{-d}$. -/
theorem measureReal_copiedTorusSet_zero {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N)) :
    (volume : Measure (UnitAddTorus (Fin d))).real (copiedTorusSet A 0) =
      (A.ncard : ℝ) * ((N : ℝ) ^ d)⁻¹ := by
  rw [measureReal_copiedTorusSet A le_rfl (by rw [mul_zero]; positivity)]
  simp [one_div, inv_pow]

/-- As $\varepsilon \to 0^+$, the Haar probability measure of $A^{\square}_\varepsilon$ converges
to $|A| N^{-d}$. -/
theorem tendsto_measureReal_copiedTorusSet_nhdsWithin_zero {N d : ℕ} [NeZero N]
    (A : Set (Fin d → ZMod N)) :
    Tendsto
      (fun ε : ℝ ↦ (volume : Measure (UnitAddTorus (Fin d))).real (copiedTorusSet A ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((A.ncard : ℝ) * ((N : ℝ) ^ d)⁻¹)) := by
  let g : ℝ → ℝ := fun ε ↦ (A.ncard : ℝ) * (max 0 (1 / (N : ℝ) - 2 * ε)) ^ d
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = (A.ncard : ℝ) * ((N : ℝ) ^ d)⁻¹ := by
    have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    dsimp only [g]
    rw [mul_zero, sub_zero, max_eq_right h1N, one_div, inv_pow]
  have heq : (fun ε : ℝ ↦ g ε) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ (volume : Measure (UnitAddTorus (Fin d))).real (copiedTorusSet A ε)) :=
    eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (measureReal_copiedTorusSet_eq_max A hε.le).symm
  rw [← hg0]
  exact (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' heq

private lemma torusCube_add_singleton_subset {N d : ℕ} [NeZero N] {δ ε : ℝ} (hδε : δ ≤ ε)
    {y : UnitAddTorus (Fin d)} (hy : ‖y‖ < δ) :
    torusCube N d ε + {y} ⊆ torusCube N d (ε - δ) := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (norm_nonneg y) hy
  have hy_coord : ∀ j : Fin d, ‖y j‖ < δ := (norm_unitAddTorus_lt_iff hδ_pos).mp hy
  have h1N_le : 1 / (N : ℝ) ≤ 1 := one_div_natCast_le_one (N := N)
  rw [Set.add_singleton]
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_torusCube_iff]
  intro j
  set r := unitAddCircleRep (q j)
  set s := unitAddCircleRep (y j)
  have hr : ε ≤ r ∧ r < 1 / (N : ℝ) - ε := hq j
  have hs_nonneg : 0 ≤ s := unitAddCircleRep_nonneg (y j)
  have hs_lt_one : s < 1 := unitAddCircleRep_lt_one (y j)
  have hs_min : min s (1 - s) < δ := by
    rw [← norm_unitAddCircle_eq_min (y j)]
    exact hy_coord j
  let t : ℝ := if s < δ then s else s - 1
  have ht_bounds : -δ < t ∧ t < δ ∧ (t : UnitAddCircle) = y j := by
    dsimp [t]
    split_ifs with hsδ
    · exact ⟨by linarith, hsδ, coe_unitAddCircleRep (y j)⟩
    · have h1s : 1 - s < δ := by
        rcases min_lt_iff.mp hs_min with h1 | h2
        · exact (hsδ h1).elim
        · exact h2
      refine ⟨by linarith, by linarith, ?_⟩
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, sub_zero, coe_unitAddCircleRep]
  have hrt_Ico : r + t ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by linarith [hr.1, ht_bounds.1], ?_⟩
    have hupper : r + t < 1 / (N : ℝ) - (ε - δ) := by linarith [hr.2, ht_bounds.2.1]
    linarith
  have hqjyj : q j + y j = ((r + t : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add, coe_unitAddCircleRep, ht_bounds.2.2]
  dsimp only
  rw [Pi.add_apply, hqjyj, unitAddCircleRep_coe_of_mem_Ico hrt_Ico]
  exact ⟨by linarith [hr.1, ht_bounds.1], by linarith [hr.2, ht_bounds.2.1]⟩

/-- Translating $A^{\square}_\varepsilon$ by an element $y \in \mathbb{T}^d$ satisfying
$\|y\| < \delta$ with $\delta \le \varepsilon$ lands inside $A^{\square}_{\varepsilon - \delta}$. -/
theorem copiedTorusSet_add_singleton_subset {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N))
    {δ ε : ℝ} (hδε : δ ≤ ε) {y : UnitAddTorus (Fin d)} (hy : ‖y‖ < δ) :
    copiedTorusSet A ε + {y} ⊆ copiedTorusSet A (ε - δ) := by
  rw [copiedTorusSet_def, copiedTorusSet_def, add_assoc]
  exact Set.add_subset_add_left (torusCube_add_singleton_subset hδε hy)

end CopyBasic

/-! ### Approximate Hamming Balls and Containment in Copied Hamming-Ball Neighborhoods -/

section ApproxHamming

/-- The approximate Hamming ball $\mathrm{Hamm}(k, \varepsilon) = \{\mathbf{x} \in \mathbb{T}^d
\mid w_\varepsilon(\mathbf{x}) \le k\}$ consisting of points in $\mathbb{T}^d$ with at most $k$
coordinates of norm at least $\varepsilon$. -/
def approxHammingBall (d k : ℕ) (ε : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x | torusCoordWeight ε x ≤ k}

/-- Definitional formula for `approxHammingBall`. -/
theorem approxHammingBall_def (d k : ℕ) (ε : ℝ) :
    approxHammingBall d k ε = {x | torusCoordWeight ε x ≤ k} := rfl

/-- Membership characterization for `approxHammingBall`. -/
@[simp, grind =]
theorem mem_approxHammingBall_iff {d k : ℕ} {ε : ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ approxHammingBall d k ε ↔ torusCoordWeight ε x ≤ k := Iff.rfl

/-- For positive threshold `0 < ε`, the origin `0 : UnitAddTorus (Fin d)` belongs to
`approxHammingBall d k ε`. -/
theorem zero_mem_approxHammingBall (d k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (0 : UnitAddTorus (Fin d)) ∈ approxHammingBall d k ε := by
  simp [torusCoordWeight_zero hε]

/-- An integer $n \in \mathbb{Z}$ lies in the Bohr-Hamming ball $BH(\bm{\alpha}; k, \varepsilon)$
if and only if $n\bm{\alpha}$ lies in the approximate Hamming ball
$\mathrm{Hamm}(k, \varepsilon)$. -/
theorem mem_bohrHammingBall_iff_zsmul_mem_approxHammingBall {d : ℕ} {α : UnitAddTorus (Fin d)}
    {k : ℕ} {ε : ℝ} {n : ℤ} :
    n ∈ bohrHammingBall α k ε ↔ n • α ∈ approxHammingBall d k ε := by simp

/-- For $0 < \eta \le \varepsilon$, adding the approximate Hamming ball $\mathrm{Hamm}(k, \eta)$ to
$A^{\square}_\varepsilon$ lands inside $(A + H_k)^{\square}_0$. -/
theorem copiedTorusSet_add_approxHammingBall_subset {N d k : ℕ} [NeZero N]
    (A : Set (Fin d → ZMod N)) {ε η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) :
    copiedTorusSet A ε + approxHammingBall d k η ⊆
      copiedTorusSet (A + modHammingBall N d k) 0 := by
  classical
  rintro _ ⟨w, hwA, u, huU, rfl⟩
  obtain ⟨a, ha, q, hq, rfl⟩ := mem_copiedTorusSet_iff.mp hwA
  rw [mem_approxHammingBall_iff] at huU
  let y : UnitAddTorus (Fin d) := fun j ↦ if ‖u j‖ < η then u j else 0
  let z : UnitAddTorus (Fin d) := fun j ↦ if ‖u j‖ < η then 0 else u j
  have hyz : y + z = u := by ext j; dsimp [y, z]; split_ifs <;> simp
  have hy_norm : ‖y‖ < η := (norm_unitAddTorus_lt_iff hη).mpr fun j ↦ by
    dsimp [y]
    split_ifs with hlt
    · exact hlt
    · simpa using hη
  have hqy_mem : q + y ∈ torusCube N d 0 :=
    torusCube_anti (sub_nonneg.mpr hηε)
      (torusCube_add_singleton_subset hηε hy_norm ⟨q, hq, y, rfl, rfl⟩)
  obtain ⟨h, q', hq', hxq', hh_zero⟩ :=
    exists_zmodToTorus_add_mem_torusCube_zero (N := N) ((q + y) + z)
  have hh_ball : h ∈ modHammingBall N d k := by
    rw [mem_modHammingBall_iff, modHammingWeight_def]
    rw [torusCoordWeight_eq_card_filter] at huU
    refine le_trans (Finset.card_le_card fun j hj ↦ ?_) huU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hlt; push Not at hlt
    have hzj : z j = 0 := by simp [z, hlt]
    exact hj ((hh_zero j).mpr (by simpa [hzj] using (hqy_mem j).2))
  refine mem_copiedTorusSet_iff.mpr ⟨a + h, ⟨a, ha, h, hh_ball, rfl⟩, q', hq', ?_⟩
  calc zmodToTorus (a + h) + q' = zmodToTorus a + (zmodToTorus h + q') := by rw [map_add, add_assoc]
    _ = zmodToTorus a + ((q + y) + z) := by rw [hxq']
    _ = (zmodToTorus a + q) + u := by rw [← hyz]; abel

private lemma closure_add_subset_closure_add_closure {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] (X Y : Set G) :
    closure (X + Y) ⊆ closure X + closure Y :=
  closure_minimal (Set.add_subset_add subset_closure subset_closure)
    ((isClosed_closure.isCompact.add isClosed_closure.isCompact).isClosed)

private lemma closure_torusCube_subset {N d : ℕ} [NeZero N] {ε' ε : ℝ} (hε' : 0 < ε')
    (hlt : ε' < ε) : closure (torusCube N d ε) ⊆ torusCube N d ε' := by
  have h1N_le : 1 / (N : ℝ) ≤ 1 := one_div_natCast_le_one (N := N)
  let μ : ℝ := (ε' + ε) / 2
  have hμ : μ = (ε' + ε) / 2 := rfl
  let F : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc μ (1 / (N : ℝ) - μ)
  have hF_closed : IsClosed F := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hpi_closed : IsClosed (Set.univ.pi fun _ : Fin d ↦ F) := isClosed_set_pi fun _ _ ↦ hF_closed
  have hsub1 : torusCube N d ε ⊆ Set.univ.pi fun _ : Fin d ↦ F := fun x hx j _ ↦
    ⟨unitAddCircleRep (x j), ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩,
      coe_unitAddCircleRep (x j)⟩
  have hsub2 : (Set.univ.pi fun _ : Fin d ↦ F) ⊆ torusCube N d ε' := fun x hx j ↦ by
    rcases hx j (Set.mem_univ j) with ⟨r, ⟨hr1, hr2⟩, hrx⟩
    rw [← hrx, unitAddCircleRep_coe_of_mem_Ico ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩
  exact (closure_minimal hsub1 hpi_closed).trans hsub2

private lemma closure_copiedTorusSet_subset {N d : ℕ} [NeZero N] (A : Set (Fin d → ZMod N))
    {ε' ε : ℝ} (hε' : 0 < ε') (hlt : ε' < ε) :
    closure (copiedTorusSet A ε) ⊆ copiedTorusSet A ε' := by
  have hfin_closed : IsClosed (zmodToTorus '' A) := (A.toFinite.image _).isClosed
  calc
    closure (copiedTorusSet A ε)
      = closure (zmodToTorus '' A + torusCube N d ε) := rfl
    _ ⊆ closure (zmodToTorus '' A) + closure (torusCube N d ε) :=
      closure_add_subset_closure_add_closure _ _
    _ ⊆ zmodToTorus '' A + torusCube N d ε' :=
      Set.add_subset_add hfin_closed.closure_eq.subset (closure_torusCube_subset hε' hlt)
    _ = copiedTorusSet A ε' := rfl

private lemma closure_approxHammingBall_subset {d k : ℕ} {η η' : ℝ} (hlt : η < η') :
    closure (approxHammingBall d k η) ⊆ approxHammingBall d k η' := by
  classical
  let C : Set (UnitAddTorus (Fin d)) :=
    ⋂ (S : Finset (Fin d)) (_ : k < S.card), ⋃ j ∈ S, {x : UnitAddTorus (Fin d) | ‖x j‖ ≤ η}
  have hC_closed : IsClosed C :=
    isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
      S.finite_toSet.isClosed_biUnion fun j _ ↦
        isClosed_le (continuous_apply j).norm continuous_const
  have hsub1 : approxHammingBall d k η ⊆ C := by
    intro x hx
    rw [mem_approxHammingBall_iff, torusCoordWeight_eq_card_filter] at hx
    simp only [C, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    intro S hS
    by_contra! hall
    have hS_sub : S ⊆ Finset.univ.filter (fun j : Fin d ↦ η ≤ ‖x j‖) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hall j hj).le⟩
    exact not_le_of_gt hS ((Finset.card_le_card hS_sub).trans hx)
  have hsub2 : C ⊆ approxHammingBall d k η' := by
    intro x hx
    rw [mem_approxHammingBall_iff, torusCoordWeight_eq_card_filter]
    by_contra! hgt
    simp only [C, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨j, hjS, hjle⟩ := hx (Finset.univ.filter fun j : Fin d ↦ η' ≤ ‖x j‖) hgt
    have hjge : η' ≤ ‖x j‖ := (Finset.mem_filter.mp hjS).2
    linarith
  exact (closure_minimal hsub1 hC_closed).trans hsub2

/-- For $0 < \eta < \varepsilon$, the topological closure of
$A^{\square}_\varepsilon + \mathrm{Hamm}(k, \eta)$ is contained in $(A + H_k)^{\square}_0$. -/
theorem closure_copiedTorusSet_add_approxHammingBall_subset {N d k : ℕ} [NeZero N]
    (A : Set (Fin d → ZMod N)) {ε η : ℝ} (hη : 0 < η) (hηε : η < ε) :
    closure (copiedTorusSet A ε + approxHammingBall d k η) ⊆
      copiedTorusSet (A + modHammingBall N d k) 0 := by
  let η' : ℝ := (2 * η + ε) / 3
  let ε' : ℝ := (η + 2 * ε) / 3
  have hη'_pos : 0 < η' := by dsimp [η']; linarith
  have hε'_pos : 0 < ε' := by dsimp [ε']; linarith
  have hη_lt : η < η' := by dsimp [η']; linarith
  have hηε' : η' ≤ ε' := by dsimp [η', ε']; linarith
  have hε_lt : ε' < ε := by dsimp [ε']; linarith
  calc
    closure (copiedTorusSet A ε + approxHammingBall d k η)
      ⊆ closure (copiedTorusSet A ε) + closure (approxHammingBall d k η) :=
        closure_add_subset_closure_add_closure _ _
    _ ⊆ copiedTorusSet A ε' + approxHammingBall d k η' :=
        Set.add_subset_add (closure_copiedTorusSet_subset A hε'_pos hε_lt)
          (closure_approxHammingBall_subset hη_lt)
    _ ⊆ copiedTorusSet (A + modHammingBall N d k) 0 :=
        copiedTorusSet_add_approxHammingBall_subset A hη'_pos hηε'

end ApproxHamming

/-! ### Density of Independent Frequencies and Rohlin Towers for Torus Rotations -/

section RohlinTorusTile

private lemma isIndependentElem_torus_iff_forall_sum_zsmul_ne_zero {d : ℕ}
    {α : UnitAddTorus (Fin d)} :
    IsIndependentElem α ↔
      ∀ γ : {γ : Fin d → ℤ // γ ≠ 0}, ∑ j : Fin d, γ.1 j • α j ≠ 0 := by
  rw [isIndependentElem_torus_iff_isNonResonantModZ_rep, UnitAddTorus.isNonResonantModZ_iff]
  have hsum : ∀ γ : Fin d → ℤ,
      ∑ j : Fin d, γ j • α j =
        ((∑ j : Fin d, (γ j : ℝ) * unitAddCircleRep (α j) : ℝ) : UnitAddCircle) := by
    intro γ
    calc
      ∑ j : Fin d, γ j • α j
        = ∑ j : Fin d, γ j • (unitAddCircleRep (α j) : UnitAddCircle) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [coe_unitAddCircleRep]
      _ = ∑ j : Fin d, (((γ j : ℝ) * unitAddCircleRep (α j) : ℝ) : UnitAddCircle) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
      _ = ((∑ j : Fin d, (γ j : ℝ) * unitAddCircleRep (α j) : ℝ) : UnitAddCircle) := by
            simp
  constructor
  · intro h γ hzero
    rw [hsum γ.1, AddCircle.coe_eq_zero_iff] at hzero
    rcases hzero with ⟨m, hm⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    exact h γ.1 γ.2 m hm.symm
  · intro h γ hγ m hm
    apply h ⟨γ, hγ⟩
    rw [hsum γ, hm, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩

/-- Independent elements form a topologically dense subset of `UnitAddTorus (Fin d)` for every
dimension `d : ℕ`. -/
theorem dense_isIndependentElem_torus (d : ℕ) :
    Dense {α : UnitAddTorus (Fin d) | IsIndependentElem α} := by
  classical
  let U : {γ : Fin d → ℤ // γ ≠ 0} → Set (UnitAddTorus (Fin d)) :=
    fun γ ↦ {α | ∑ j : Fin d, γ.1 j • α j ≠ 0}
  have hEq : {α : UnitAddTorus (Fin d) | IsIndependentElem α} = ⋂ γ, U γ := by
    ext α
    rw [Set.mem_ofPred_eq, isIndependentElem_torus_iff_forall_sum_zsmul_ne_zero]
    simp [U]
  have hOpen : ∀ γ, IsOpen (U γ) := fun γ ↦ by
    have hcont : Continuous (fun α : UnitAddTorus (Fin d) ↦ ∑ j : Fin d, γ.1 j • α j) := by
      fun_prop
    exact isClosed_singleton.isOpen_compl.preimage hcont
  have hDense : ∀ γ, Dense (U γ) := fun γ ↦ by
    rw [Metric.dense_iff]
    intro α δ hδ
    by_cases hα : α ∈ U γ
    · exact ⟨α, Metric.mem_ball_self hδ, hα⟩
    · have hsum0 : ∑ j : Fin d, γ.1 j • α j = 0 := not_not.mp hα
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, γ.1 j₀ ≠ 0 := Function.ne_iff.mp γ.2
      let c : ℝ := |(γ.1 j₀ : ℝ)|
      have hc_def : c = |(γ.1 j₀ : ℝ)| := rfl
      have hc1 : 1 ≤ c := by
        have hZ : (1 : ℤ) ≤ |γ.1 j₀| := Int.one_le_abs hj₀
        rw [hc_def]
        exact_mod_cast hZ
      have hc_pos : 0 < c := by linarith
      let r : ℝ := min (δ / 2) (1 / (2 * c))
      have hr_pos : 0 < r := lt_min (half_pos hδ) (by positivity)
      have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hr_le_c : r ≤ 1 / (2 * c) := min_le_right _ _
      let β : UnitAddTorus (Fin d) := α + fun j ↦ if j = j₀ then (r : UnitAddCircle) else 0
      refine ⟨β, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, norm_unitAddTorus_lt_iff hδ]
        intro j
        have hsub : (β - α) j = if j = j₀ then (r : UnitAddCircle) else 0 := by simp [β]
        rw [hsub]
        split_ifs
        · calc
            ‖(r : UnitAddCircle)‖ ≤ ‖r‖ := QuotientAddGroup.norm_mk_le_norm
            _ = r := by rw [Real.norm_eq_abs, abs_of_pos hr_pos]
            _ < δ := hr_lt_δ
        · simpa using hδ
      · change ∑ j : Fin d, γ.1 j • β j ≠ 0
        have hβ_sum : ∑ j : Fin d, γ.1 j • β j = (((γ.1 j₀ : ℝ) * r : ℝ) : UnitAddCircle) := by
          have hsplit : ∑ j : Fin d, γ.1 j • β j =
              (∑ j : Fin d, γ.1 j • α j) +
                ∑ j : Fin d, γ.1 j • (if j = j₀ then (r : UnitAddCircle) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [β]
          rw [hsplit, hsum0, zero_add, Finset.sum_eq_single j₀]
          · simp only [↓reduceIte]
            rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
          · intro j _ hj
            simp [hj]
          · simp
        rw [hβ_sum]
        intro hzero
        rw [AddCircle.coe_eq_zero_iff] at hzero
        rcases hzero with ⟨m, hm⟩
        simp only [zsmul_eq_mul, mul_one] at hm
        have habs : |(m : ℝ)| = c * r := by rw [hm, abs_mul, abs_of_pos hr_pos]
        have hm_ne : m ≠ 0 := fun hm0 ↦ by
          have hcr_pos : 0 < c * r := mul_pos hc_pos hr_pos
          rw [hm0, Int.cast_zero, abs_zero] at habs; linarith
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
        have hcr_half : c * r ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hr_le_c hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])
        linarith
  rw [hEq]
  exact dense_iInter_of_isOpen hOpen hDense

private lemma disjoint_add_nsmul_singleton_iff {G : Type*} [AddCommGroup G] (S : Set G) (m n : ℕ)
    (α : G) : Disjoint (S + {m • α}) (S + {n • α}) ↔ n • α - m • α ∉ S - S := by
  rw [Set.disjoint_left]
  constructor
  · intro hdisj hmem
    rcases Set.mem_sub.mp hmem with ⟨e₁, he₁, e₂, he₂, hsub⟩
    have heq : e₁ + m • α = e₂ + n • α := by
      calc e₁ + m • α = (e₁ - e₂) + e₂ + m • α := by abel
        _ = (n • α - m • α) + e₂ + m • α := by rw [hsub]
        _ = e₂ + n • α := by abel
    exact hdisj ⟨e₁, he₁, m • α, rfl, rfl⟩ ⟨e₂, he₂, n • α, rfl, heq.symm⟩
  · rintro hnot _ ⟨e₁, he₁, _, rfl, rfl⟩ ⟨e₂, he₂, _, rfl, heq⟩
    change e₂ + n • α = e₁ + m • α at heq
    exact hnot ⟨e₁, he₁, e₂, he₂, by
      calc e₁ - e₂ = (e₁ + m • α) - e₂ - m • α := by abel
        _ = (e₂ + n • α) - e₂ - m • α := by rw [heq]
        _ = n • α - m • α := by abel⟩

/-- For every Hamming parameter $k \in \mathbb{N}$, prime $p$, and $\varepsilon > 0$, there exist
a dimension $d > k$, a radius $\eta > 0$, Borel measurable sets $E \subseteq E' \subseteq
\mathbb{T}^d$, and an independent element $\bm{\alpha} \in \mathbb{T}^d$ such that the translates
$E' + n\bm{\alpha}$ ($0 \le n < p$) are pairwise disjoint, $\mu(E) > \frac{1 - \varepsilon}{p}$,
$E + \mathrm{Hamm}(k, \eta) \subseteq E'$, and
$E + \{n\bm{\alpha} \mid n \in BH(\bm{\alpha}; k, \eta)\} \subseteq E'$. -/
theorem exists_torusTile (k : ℕ) (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (η : ℝ) (E E' : Set (UnitAddTorus (Fin d))) (α : UnitAddTorus (Fin d)),
      k < d ∧ 0 < η ∧ MeasurableSet E ∧ MeasurableSet E' ∧ IsIndependentElem α ∧
      Set.PairwiseDisjoint (Set.Ico 0 p) (fun n : ℕ ↦ E' + {n • α}) ∧
      (1 - ε) / (p : ℝ) <
        (volume : Measure (UnitAddTorus (Fin d))).real E ∧
      E + approxHammingBall d k η ⊆ E' ∧
      E + (fun n : ℤ ↦ n • α) '' bohrHammingBall α k η ⊆ E' ∧
      E ⊆ E' := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨d, A, A₁, hkd, hA_card, _, hA_hamm, hA₁_disj⟩ :=
    exists_gt_gpTile p k (half_pos hε₀_pos)
  have hcard_univ : (Fintype.card (Fin d → ZMod p) : ℝ) = (p : ℝ) ^ d := by
    simp [ZMod.card]
  have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ d := by positivity
  have hA_dens : (1 - ε₀ / 2) / (p : ℝ) < (A.ncard : ℝ) * ((p : ℝ) ^ d)⁻¹ := by
    rw [hcard_univ] at hA_card
    exact (lt_mul_inv_iff₀ hp_pow_pos).mpr hA_card
  have htarget_lt : (1 - ε₀) / (p : ℝ) < (A.ncard : ℝ) * ((p : ℝ) ^ d)⁻¹ := by
    have hgap : (1 - ε₀) / (p : ℝ) < (1 - ε₀ / 2) / (p : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hp_pos
    exact hgap.trans hA_dens
  have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 - ε₀) / (p : ℝ) < (volume : Measure (UnitAddTorus (Fin d))).real (copiedTorusSet A δ) :=
    (tendsto_measureReal_copiedTorusSet_nhdsWithin_zero A).eventually (Ioi_mem_nhds htarget_lt)
  have hnhds_ne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  obtain ⟨δ, hδ_meas, hδ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have h2η : 2 * η = δ := by ring
  let E : Set (UnitAddTorus (Fin d)) := copiedTorusSet A (2 * η)
  let U : Set (UnitAddTorus (Fin d)) := approxHammingBall d k η
  let E' : Set (UnitAddTorus (Fin d)) := closure (E + U)
  have hE'_sub : E' ⊆ copiedTorusSet A₁ 0 :=
    (closure_copiedTorusSet_add_approxHammingBall_subset A hη_pos (by linarith)).trans
      (copiedTorusSet_mono hA_hamm 0)
  have hA₁_torus_disj : Set.PairwiseDisjoint (Set.Ico 0 p)
      (fun n : ℕ ↦ copiedTorusSet A₁ 0 + {n • zmodToTorus (1 : Fin d → ZMod p)}) := by
    have h := pairwiseDisjoint_copiedTorusSet hA₁_disj (le_rfl : (0 : ℝ) ≤ 0)
    simpa only [copiedTorusSet_add_nsmul_one] using h
  let W : Set (UnitAddTorus (Fin d)) :=
    {α | Set.PairwiseDisjoint (Set.Ico 0 p) (fun n : ℕ ↦ E' + {n • α})}
  have hW_ne : W.Nonempty := by
    refine ⟨zmodToTorus (1 : Fin d → ZMod p), fun m hm n hn hmn ↦ ?_⟩
    exact (hA₁_torus_disj hm hn hmn).mono
      (Set.add_subset_add_right hE'_sub) (Set.add_subset_add_right hE'_sub)
  have hdiff_closed : IsClosed (E' - E') := by
    rw [sub_eq_add_neg]
    exact (isClosed_closure.isCompact.add isClosed_closure.neg.isCompact).isClosed
  have hW_eq : W =
      ⋂ m ∈ Finset.range p, ⋂ n ∈ Finset.range p, ⋂ (_ : m ≠ n),
        {α : UnitAddTorus (Fin d) | Disjoint (E' + {m • α}) (E' + {n • α})} := by
    ext α
    simp only [W, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, Set.mem_Ico, _root_.zero_le,
      true_and, Finset.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  have hW_open : IsOpen W := by
    rw [hW_eq]
    refine isOpen_biInter_finset fun m _ ↦ isOpen_biInter_finset fun n _ ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
    have hpre : {α : UnitAddTorus (Fin d) | Disjoint (E' + {m • α}) (E' + {n • α})} =
        (fun α : UnitAddTorus (Fin d) ↦ n • α - m • α) ⁻¹' (E' - E')ᶜ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
      exact disjoint_add_nsmul_singleton_iff E' m n α
    rw [hpre]
    exact hdiff_closed.isOpen_compl.preimage ((continuous_nsmul n).sub (continuous_nsmul m))
  obtain ⟨α, hαW, hα_indep⟩ :=
    (dense_isIndependentElem_torus d).inter_open_nonempty W hW_open hW_ne
  refine ⟨d, η, E, E', α, hkd, hη_pos, measurableSet_copiedTorusSet A (2 * η),
    isClosed_closure.measurableSet, hα_indep, hαW, ?_, subset_closure, ?_, ?_⟩
  · have hle : (1 - ε) / (p : ℝ) ≤ (1 - ε₀) / (p : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hp_pos.le
    exact hle.trans_lt (by simpa [E, h2η] using hδ_meas)
  · refine (Set.add_subset_add_left ?_).trans subset_closure
    rintro _ ⟨n, hn, rfl⟩
    exact mem_bohrHammingBall_iff_zsmul_mem_approxHammingBall.mp hn
  · exact fun x hx ↦ subset_closure ⟨x, hx, 0, zero_mem_approxHammingBall d k hη_pos, add_zero x⟩

end RohlinTorusTile

end Papers.arxiv_2002_06994
