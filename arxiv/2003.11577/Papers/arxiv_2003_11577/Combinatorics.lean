module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "Large Parts of Random
   Plane Partitions: a Poisson Limit Theorem", arXiv:2003.11577,
   https://arxiv.org/abs/2003.11577. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanePartition.StanleyTrace
public import Papers.arxiv_2003_11577.Defs

/-!
# Combinatorics of Plane Partitions for `arxiv-2003.11577`

This module formalizes:
- Basic identities for `conjugateTrace`, `largeConjugateTraceParts`, and `partCountAtLevel`;
- Stanley's row-conjugation involution (`rowConjugate`) preserving volume and row count and
  interchanging conjugate trace with trace, yielding equinumerosity of bounded-row trace and
  conjugate-trace counts (`\ref{tr}`), equal uniform distributions on $\Omega(n)$, and Stanley's
  bivariate generating function identity (`\ref{stangf}`, `main.tex:230-234`);
- Verification of all numerical statistics for the running example plane partition of volume $20$;
- Equivalence of $\{X_{m,n} = 0\}$ with $\{L_n \le m\}$, MacMahon's generating function identity
  (`macMahon_generating_function`), the bounded-height generating product, and an explicit upper
  tail bound for $L_n > M$ and $X_{m,n} > 0$;
- Concrete, standard-Lean-axioms refutations of the claimed multivariate generating function
  identities in Section 2 (`Lemma 1`, both as stated and with swapped index, and the limiting
  identities `(\ref{gff})` and `(\ref{xgf})`), together with non-vacuity witnesses on $\Omega(n)$.
-/

namespace Papers.arxiv_2003_11577

public section

open scoped BigOperators
open PowerSeries

/-! ### Basic properties and Stanley's row-conjugation involution -/

private lemma entry_le_volume (π : PlanePartition) (i j : ℕ) : π i j ≤ π.volume :=
  (PlanePartition.fitsInBox_iff.mp (PlanePartition.fitsInBox_of_volume_le le_rfl)).1 i j

private lemma lt_volume_of_entry_pos {π : PlanePartition} {i j : ℕ} (h : 0 < π i j) :
    i < π.volume ∧ j < π.volume := by
  have hbox :=
    (PlanePartition.fitsInBox_iff.mp (PlanePartition.fitsInBox_of_volume_le (π := π) le_rfl)).2
  constructor <;> by_contra hge
  · have h0 := hbox i j (Or.inl (not_lt.mp hge)); omega
  · have h0 := hbox i j (Or.inr (not_lt.mp hge)); omega

/-- The conjugate trace decomposes as the sum of level-filtered part counts over $1 \le k \le
|\pi|$. -/
theorem conjugateTrace_eq_sum_partCountAtLevel (π : PlanePartition) :
    conjugateTrace π = ∑ k ∈ Finset.Icc 1 π.volume, partCountAtLevel k π := by
  rw [conjugateTrace_def]
  have hmap : ∀ p ∈ π.support.filter (fun p ↦ p.1 + 1 ≤ π p.1 p.2),
      π p.1 p.2 ∈ Finset.Icc 1 π.volume := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨by omega, entry_le_volume π p.1 p.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [partCountAtLevel_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  constructor
  · rintro ⟨⟨hmem, hle⟩, rfl⟩; exact ⟨hmem, rfl, hle⟩
  · rintro ⟨hmem, rfl, hle⟩; exact ⟨⟨hmem, hle⟩, rfl⟩

/-- For $m \ge 0$, the large conjugate-trace part count decomposes as the sum of level-filtered
part counts over $\lfloor m \rfloor < k \le |\pi|$. -/
theorem largeConjugateTraceParts_eq_sum_partCountAtLevel {m : ℝ} (hm : 0 ≤ m)
    (π : PlanePartition) :
    largeConjugateTraceParts m π = ∑ k ∈ Finset.Ioc ⌊m⌋₊ π.volume, partCountAtLevel k π := by
  rw [largeConjugateTraceParts_def]
  have hmap : ∀ p ∈ π.support.filter (fun p ↦ p.1 + 1 ≤ π p.1 p.2 ∧ m < (π p.1 p.2 : ℝ)),
      π p.1 p.2 ∈ Finset.Ioc ⌊m⌋₊ π.volume := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨(Nat.floor_lt hm).mpr hp.2.2, entry_le_volume π p.1 p.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [partCountAtLevel_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
  constructor
  · rintro ⟨⟨hmem, hle, _⟩, rfl⟩; exact ⟨hmem, rfl, hle⟩
  · rintro ⟨hmem, rfl, hle⟩; exact ⟨⟨hmem, hle, (Nat.floor_lt hm).mp hk.1⟩, rfl⟩

/-- Entrywise characterization of row conjugation: $j < \pi'(i, k)$ iff $k < \pi(i, j)$. -/
theorem lt_rowConjugate_iff (π : PlanePartition) (i j k : ℕ) :
    j < rowConjugate π i k ↔ k < π i j := by
  rw [rowConjugate_apply]
  constructor
  · intro hlt
    by_contra hle
    have hsub : (Finset.range (π.volume + 1)).filter (fun m ↦ k < π i m) ⊆ Finset.range j := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra hmj
      have hanti : π i m ≤ π i j := π.antitone (le_refl i) (not_lt.mp hmj)
      omega
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range j)
    omega
  · intro hlt
    have hsub : Finset.range (j + 1) ⊆ (Finset.range (π.volume +
      1)).filter (fun m ↦ k < π i m) := by
      intro m hm
      simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢
      have hmle : m ≤ j := Nat.lt_succ_iff.mp hm
      have hklt : k < π i m := lt_of_lt_of_le hlt (π.antitone le_rfl hmle)
      have hpos : 0 < π i m := by omega
      exact ⟨Nat.lt_succ_of_lt (lt_volume_of_entry_pos hpos).2, hklt⟩
    have hcard := (Finset.card_range (j + 1)).symm.le.trans (Finset.card_le_card hsub)
    omega

/-- Stanley's row-conjugation operation is an involution on plane partitions. -/
theorem rowConjugate_involutive : Function.Involutive rowConjugate := by
  intro π
  rw [PlanePartition.ext_iff_apply]
  intro i j
  refine le_antisymm ?_ ?_ <;> by_contra h
  · have hlt := not_le.mp h
    have h1 := (lt_rowConjugate_iff (rowConjugate π) i (π i j) j).mp hlt
    have h2 := (lt_rowConjugate_iff π i j (π i j)).mp h1
    omega
  · have hlt := not_le.mp h
    have h1 := (lt_rowConjugate_iff π i j (rowConjugate (rowConjugate π) i j)).mpr hlt
    have h2 := (lt_rowConjugate_iff (rowConjugate π) i (rowConjugate (rowConjugate π) i j) j).mpr h1
    omega

/-- Row conjugation preserves the volume of a plane partition. -/
theorem volume_rowConjugate (π : PlanePartition) : (rowConjugate π).volume = π.volume := by
  rw [← SolidYoungDiagram.volume_symm_equivPlanePartition (rowConjugate π),
    ← SolidYoungDiagram.volume_symm_equivPlanePartition π,
    SolidYoungDiagram.volume_def, SolidYoungDiagram.volume_def]
  refine Finset.card_bij (fun x _ ↦ (x.1, x.2.2, x.2.1)) ?_ ?_ ?_
  · intro x hx
    rw [SolidYoungDiagram.mem_cells, SolidYoungDiagram.mem_equivPlanePartition_symm] at hx ⊢
    exact (lt_rowConjugate_iff π x.1 x.2.2 x.2.1).mp hx
  · intro x _ y _ hxy
    rcases x with ⟨i₁, j₁, k₁⟩; rcases y with ⟨i₂, j₂, k₂⟩
    simp only [Prod.mk.injEq] at hxy ⊢
    exact ⟨hxy.1, hxy.2.2, hxy.2.1⟩
  · intro y hy
    refine ⟨(y.1, y.2.2, y.2.1), ?_, by rcases y with ⟨i, j, k⟩; rfl⟩
    rw [SolidYoungDiagram.mem_cells, SolidYoungDiagram.mem_equivPlanePartition_symm] at hy ⊢
    exact (lt_rowConjugate_iff π y.1 y.2.1 y.2.2).mpr hy

/-- Row conjugation preserves the number of nonzero rows of a plane partition. -/
theorem numRows_rowConjugate (π : PlanePartition) : numRows (rowConjugate π) = numRows π := by
  rw [numRows_def, numRows_def, volume_rowConjugate]
  congr 1
  ext i
  simp only [Finset.mem_filter, lt_rowConjugate_iff]

/-- The conjugate trace of a plane partition equals the trace of its row-conjugate. -/
theorem conjugateTrace_eq_trace_rowConjugate (π : PlanePartition) :
    conjugateTrace π = trace (rowConjugate π) := by
  rw [trace_def, volume_rowConjugate, conjugateTrace_def]
  simp_rw [rowConjugate_apply]
  have hsum : ∑ i ∈ Finset.range (π.volume + 1),
      ((Finset.range (π.volume + 1)).filter fun j ↦ i < π i j).card =
      ((Finset.range (π.volume + 1) ×ˢ Finset.range (π.volume + 1)).filter
        fun p ↦ p.1 < π p.1 p.2).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hsum]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, PlanePartition.mem_support, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, hle⟩
    have hpos : 0 < π i j := by omega
    have hlt := lt_volume_of_entry_pos hpos
    exact ⟨⟨Nat.lt_succ_of_lt hlt.1, Nat.lt_succ_of_lt hlt.2⟩, by omega⟩
  · rintro ⟨_, hlt⟩
    exact ⟨by omega, by omega⟩

/-- Stanley's equinumerosity identity: plane partitions of $n$ with at most $l$ rows and
conjugate trace $t$ are equinumerous with those having at most $l$ rows and trace $t$. -/
theorem countConjugateTraceBoundedRows_eq_countTraceBoundedRows (l t n : ℕ) :
    countConjugateTraceBoundedRows l t n = countTraceBoundedRows l t n := by
  rw [countConjugateTraceBoundedRows_def, countTraceBoundedRows_def]
  refine Nat.card_congr
    { toFun := fun ⟨⟨π, hvol⟩, hrows, hct⟩ ↦
        ⟨⟨rowConjugate π, (volume_rowConjugate π).trans hvol⟩,
          (numRows_rowConjugate π).trans_le hrows,
          (conjugateTrace_eq_trace_rowConjugate π).symm.trans hct⟩
      invFun := fun ⟨⟨π, hvol⟩, hrows, htr⟩ ↦
        ⟨⟨rowConjugate π, (volume_rowConjugate π).trans hvol⟩,
          (numRows_rowConjugate π).trans_le hrows,
          by rw [conjugateTrace_eq_trace_rowConjugate, rowConjugate_involutive]; exact htr⟩
      left_inv := fun ⟨⟨π, _⟩, _, _⟩ ↦ by ext1; exact Subtype.ext (rowConjugate_involutive π)
      right_inv := fun ⟨⟨π, _⟩, _, _⟩ ↦ by ext1; exact Subtype.ext (rowConjugate_involutive π) }

/-- Conjugate trace and trace have the same uniform distribution on $\Omega(n)$. -/
theorem planeProb_conjugateTrace_eq_planeProb_trace (n t : ℕ) :
    planeProb n (fun π ↦ conjugateTrace π = t) = planeProb n (fun π ↦ trace π = t) := by
  rw [planeProb_def, planeProb_def]
  congr 2
  refine Nat.card_congr
    { toFun := fun ⟨⟨π, hvol⟩, hct⟩ ↦
        ⟨⟨rowConjugate π, (volume_rowConjugate π).trans hvol⟩,
          (conjugateTrace_eq_trace_rowConjugate π).symm.trans hct⟩
      invFun := fun ⟨⟨π, hvol⟩, htr⟩ ↦
        ⟨⟨rowConjugate π, (volume_rowConjugate π).trans hvol⟩,
          by rw [conjugateTrace_eq_trace_rowConjugate, rowConjugate_involutive]; exact htr⟩
      left_inv := fun ⟨⟨π, _⟩, _⟩ ↦ by ext1; exact Subtype.ext (rowConjugate_involutive π)
      right_inv := fun ⟨⟨π, _⟩, _⟩ ↦ by ext1; exact Subtype.ext (rowConjugate_involutive π) }

/-- The **bivariate conjugate-trace generating series**
$1 + \sum_{n \ge 1} \sum_{t \ge 1} T^*_t(n) y^t x^n \in
(R\llbracket X \rrbracket)\llbracket X \rrbracket$, with inner indeterminate $x$ (volume) and
outer indeterminate $y$ (conjugate trace), from `(\ref{stangf})` (`main.tex:230-234`). -/
noncomputable def conjugateTraceGeneratingSeries (R : Type*) [CommRing R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
    (Nat.card {π : PlanePartition // π.volume = i ∧ conjugateTrace π = j} : R)

/-- Explicit bivariate power-series formula for `conjugateTraceGeneratingSeries`. -/
theorem conjugateTraceGeneratingSeries_def (R : Type*) [CommRing R] :
    conjugateTraceGeneratingSeries R = PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
      (Nat.card {π : PlanePartition // π.volume = i ∧ conjugateTrace π = j} : R) := by rfl

/-- Iterated coefficient extraction $[x^i][y^j]$ on `conjugateTraceGeneratingSeries R`. -/
@[simp, grind =] theorem coeff_coeff_conjugateTraceGeneratingSeries (R : Type*) [CommRing R]
    (j i : ℕ) :
    coeff i (coeff j (conjugateTraceGeneratingSeries R)) =
      (Nat.card {π : PlanePartition // π.volume = i ∧ conjugateTrace π = j} : R) := by
  rw [conjugateTraceGeneratingSeries_def, coeff_mk, coeff_mk]

/-- Equinumerosity of plane partitions of volume $n$ with conjugate trace $t$ vs. trace $t$,
$T^*_t(n) = T_t(n)$. -/
theorem natCard_volume_and_conjugateTrace_eq (n t : ℕ) :
    Nat.card {π : PlanePartition // π.volume = n ∧ conjugateTrace π = t} =
      Nat.card {π : PlanePartition // π.volume = n ∧ π.trace = t} := by
  refine Nat.card_congr
    { toFun := fun ⟨π, hvol, hct⟩ ↦
        ⟨rowConjugate π, (volume_rowConjugate π).trans hvol,
          (conjugateTrace_eq_trace_rowConjugate π).symm.trans hct⟩
      invFun := fun ⟨π, hvol, htr⟩ ↦
        ⟨rowConjugate π, (volume_rowConjugate π).trans hvol, by
          rw [conjugateTrace_eq_trace_rowConjugate, rowConjugate_involutive]
          exact htr⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext (rowConjugate_involutive π)
      right_inv := fun ⟨π, _⟩ ↦ Subtype.ext (rowConjugate_involutive π) }

open scoped PowerSeries.WithPiTopology in
/-- **Stanley's bivariate trace and conjugate-trace generating function identity**
(`main.tex:230-234`, eq. `(\ref{stangf})`): over any Hausdorff topological commutative ring $R$
(in particular $R$ with the discrete topology), both the conjugate-trace generating series and
Stanley's trace generating series equal $\prod'_{m : \mathbb{N}} (1 - y x^{m + 1})^{-(m + 1)}$. -/
theorem stanley_conjugateTrace_trace_generating_function (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    conjugateTraceGeneratingSeries R = PlanePartition.traceGeneratingSeries R ∧
      PlanePartition.traceGeneratingSeries R = ∏' m : ℕ, PlanePartition.stanleyFactor R m := by
  refine ⟨?_, (PlanePartition.tprod_stanleyFactor R).symm⟩
  ext j i
  rw [coeff_coeff_conjugateTraceGeneratingSeries, PlanePartition.coeff_coeff_traceGeneratingSeries,
    natCard_volume_and_conjugateTrace_eq]

/-! ### Running example plane partition of volume $20$ -/

private lemma examplePlanePartition_support :
    examplePlanePartition.support =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} := by
  ext ⟨i, j⟩
  simp only [PlanePartition.mem_support, examplePlanePartition_apply, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  split_ifs <;> omega

/-- The running example plane partition has volume $20$. -/
theorem volume_examplePlanePartition : examplePlanePartition.volume = 20 := by
  rw [PlanePartition.volume_def, examplePlanePartition_support]
  simp [examplePlanePartition_apply]

/-- The running example plane partition has $3$ nonzero rows. -/
theorem numRows_examplePlanePartition : numRows examplePlanePartition = 3 := by
  rw [numRows_def, volume_examplePlanePartition]
  have hfilt : (Finset.range 21).filter (fun i ↦ 0 < examplePlanePartition i 0) = {0, 1, 2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, examplePlanePartition_apply, Finset.mem_insert,
      Finset.mem_singleton]
    split_ifs <;> omega
  rw [hfilt]
  decide

/-- The running example plane partition has $9$ nonzero parts. -/
theorem numParts_examplePlanePartition : numParts examplePlanePartition = 9 := by
  rw [numParts_def, examplePlanePartition_support]
  decide

/-- The running example plane partition has conjugate trace $6$. -/
theorem conjugateTrace_examplePlanePartition : conjugateTrace examplePlanePartition = 6 := by
  rw [conjugateTrace_def, examplePlanePartition_support]
  have hfilt : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0),
      (2, 1)} : Finset (ℕ × ℕ)).filter (fun p ↦ p.1 + 1 ≤ examplePlanePartition p.1 p.2) =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      examplePlanePartition_apply]
    split_ifs <;> omega
  rw [hfilt]
  decide

/-- The row-conjugate of the running example plane partition has trace $6$. -/
theorem trace_rowConjugate_examplePlanePartition :
    trace (rowConjugate examplePlanePartition) = 6 := by
  rw [← conjugateTrace_eq_trace_rowConjugate]
  exact conjugateTrace_examplePlanePartition

/-- Values of the large conjugate-trace part count $X_{m, 20}$ on the running example for
$m = 0, 1, 2, 3$. -/
theorem largeConjugateTraceParts_examplePlanePartition :
    largeConjugateTraceParts 0 examplePlanePartition = 6 ∧
    largeConjugateTraceParts 1 examplePlanePartition = 4 ∧
    largeConjugateTraceParts 2 examplePlanePartition = 3 ∧
    largeConjugateTraceParts 3 examplePlanePartition = 2 := by
  have eval_at (k : ℕ) :
      largeConjugateTraceParts (k : ℝ) examplePlanePartition =
        (({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0),
          (2, 1)} : Finset (ℕ × ℕ)).filter
            fun p ↦ p.1 + 1 ≤ examplePlanePartition p.1 p.2 ∧
              k < examplePlanePartition p.1 p.2).card := by
    rw [largeConjugateTraceParts_def, examplePlanePartition_support]
    congr 1; ext p; simp [Nat.cast_lt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using (eval_at 0).trans (by
      have h : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0),
          (2, 1)} : Finset (ℕ × ℕ)).filter
          (fun p ↦ p.1 + 1 ≤ examplePlanePartition p.1 p.2 ∧ 0 < examplePlanePartition p.1 p.2) =
          {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, examplePlanePartition_apply]
        split_ifs <;> omega
      rw [h]; decide)
  · simpa only [Nat.cast_one] using (eval_at 1).trans (by
      have h : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0),
          (2, 1)} : Finset (ℕ × ℕ)).filter
          (fun p ↦ p.1 + 1 ≤ examplePlanePartition p.1 p.2 ∧ 1 < examplePlanePartition p.1 p.2) =
          {(0, 0), (0, 1), (1, 0), (1, 1)} := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, examplePlanePartition_apply]
        split_ifs <;> omega
      rw [h]; decide)
  · simpa only [Nat.cast_ofNat] using (eval_at 2).trans (by
      have h : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0),
          (2, 1)} : Finset (ℕ × ℕ)).filter
          (fun p ↦ p.1 + 1 ≤ examplePlanePartition p.1 p.2 ∧ 2 < examplePlanePartition p.1 p.2) =
          {(0, 0), (0, 1), (1, 0)} := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, examplePlanePartition_apply]
        split_ifs <;> omega
      rw [h]; decide)
  · simpa only [Nat.cast_ofNat] using (eval_at 3).trans (by
      have h : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0),
          (2, 1)} : Finset (ℕ × ℕ)).filter
          (fun p ↦ p.1 + 1 ≤ examplePlanePartition p.1 p.2 ∧ 3 < examplePlanePartition p.1 p.2) =
          {(0, 0), (0, 1)} := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, examplePlanePartition_apply]
        split_ifs <;> omega
      rw [h]; decide)

/-! ### Structural equivalence and MacMahon bounded-height tail bound -/

/-- For $m \ge 0$, the large conjugate-trace part count vanishes iff the largest part is at most
$m$. -/
theorem largeConjugateTraceParts_eq_zero_iff_largestPart_le {m : ℝ} (hm : 0 ≤ m)
    (π : PlanePartition) :
    largeConjugateTraceParts m π = 0 ↔ (largestPart π : ℝ) ≤ m := by
  rw [largeConjugateTraceParts_def, largestPart_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h
    by_contra hlt
    have hm_lt : m < (π 0 0 : ℝ) := not_le.mp hlt
    have hpos : 0 < π 0 0 := by
      have : (0 : ℝ) < (π 0 0 : ℝ) := lt_of_le_of_lt hm hm_lt
      exact_mod_cast this
    have hmem : (0, 0) ∈ π.support := PlanePartition.mem_support.mpr hpos.ne'
    exact h hmem ⟨Nat.succ_le_of_lt hpos, hm_lt⟩
  · intro hle p _ hcond
    have hp : (π p.1 p.2 : ℝ) ≤ (π 0 0 : ℝ) :=
      Nat.cast_le.mpr (π.antitone (Nat.zero_le p.1) (Nat.zero_le p.2))
    linarith [hcond.2]

/-- MacMahon's generating function identity for plane partitions over any commutative ring. -/
theorem macMahon_generating_function (R : Type*) [CommRing R] :
    PlanePartition.generatingSeries R = PowerSeries.macMahonSeries R :=
  PlanePartition.generatingSeries_eq_macMahonSeries R

private lemma coeff_mul_prod_one_sub_X_pow {R ι : Type*} [CommRing R] (f : R⟦X⟧) (s : Finset ι)
    (e : ι → ℕ) {n : ℕ} (he : ∀ i ∈ s, n < e i) :
    coeff n (f * ∏ i ∈ s, (1 - (X : R⟦X⟧) ^ e i)) = coeff n f := by
  classical
  induction s using Finset.induction generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih _ fun i hi ↦ he i (Finset.mem_insert_of_mem hi)]
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact (X_pow_dvd_iff.mp ⟨-f, by ring⟩) n (he a (Finset.mem_insert_self a s)))

/-- Bounded-height generating product: for $n \le N$, the number of plane partitions of $n$ with
largest part at most $M$ equals $[X^n] \prod_{r=1}^{N} (1 - X^r)^{-\min(r, M)}$. -/
theorem card_largestPart_le_eq_coeff_prod (n M N : ℕ) (hnN : n ≤ N) :
    (Nat.card {π : PlanePartitionOf n // largestPart π.1 ≤ M} : ℤ) =
      PowerSeries.coeff n
        (∏ r ∈ Finset.range N,
          (((PowerSeries.oneSubXPowUnit ℤ (r + 1) (Nat.succ_ne_zero r))⁻¹ ^
            (min (r + 1) M) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
  classical
  set K := N + 1
  set P := Finset.range K ×ˢ Finset.range K
  set S : ℤ⟦X⟧ := ∑ π : BoxPlanePartition K K M, (X : ℤ⟦X⟧) ^ π.1.volume
  set U : ℤ⟦X⟧ := ∏ r ∈ Finset.range N,
    (((oneSubXPowUnit ℤ (r + 1) (Nat.succ_ne_zero r))⁻¹ ^ (min (r + 1) M) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  set D : ℤ⟦X⟧ := ∏ r ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (r + 1)) ^ (min (r + 1) M)
  set E : ℤ⟦X⟧ := ∏ r ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (r + 1)) ^ (r + 1 - min (r + 1) M)
  set V : ℤ⟦X⟧ := ∏ r ∈ Finset.range N,
    (((oneSubXPowUnit ℤ (r + 1) (Nat.succ_ne_zero r))⁻¹ ^
      (r + 1 - min (r + 1) M) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  have heqv : {π : PlanePartitionOf n // largestPart π.1 ≤ M} ≃
      {π : BoxPlanePartition K K M // π.1.volume = n} :=
    { toFun := fun ⟨⟨π, hvol⟩, hM⟩ ↦
        ⟨⟨π, PlanePartition.fitsInBox_iff.mpr
          ⟨fun i j ↦ (π.antitone (Nat.zero_le i) (Nat.zero_le j)).trans
              (by simpa only [PlanePartition.entry_eq_coe, ← largestPart_def] using hM),
            (PlanePartition.fitsInBox_iff.mp
              (PlanePartition.fitsInBox_of_volume_le (N := K) (by omega))).2⟩⟩, hvol⟩
      invFun := fun ⟨⟨π, hbox⟩, hvol⟩ ↦
        ⟨⟨π, hvol⟩, by rw [largestPart_def]; exact (PlanePartition.fitsInBox_iff.mp hbox).1 0 0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : (Nat.card {π : PlanePartitionOf n // largestPart π.1 ≤ M} : ℤ) = coeff n S := by
    rw [map_sum, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [coeff_X_pow, eq_comm]
  have hDU : D * U = 1 := by
    dsimp only [D, U]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rw [← val_oneSubXPowUnit (R := ℤ) (r + 1) (Nat.succ_ne_zero r), ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have hEV : E * V = 1 := by
    dsimp only [E, V]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rw [← val_oneSubXPowUnit (R := ℤ) (r + 1) (Nat.succ_ne_zero r), ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have hPlow : ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N),
      (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + 1)) = D * E := by
    rw [← Finset.prod_fiberwise_of_maps_to fun _ hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2]
    dsimp only [D, E]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hlt := Finset.mem_range.mp hr
    have hfib : ((P.filter fun p : ℕ × ℕ ↦ p.1 + p.2 < N).filter fun p ↦ p.1 + p.2 = r) =
        (Finset.range (r + 1)).image fun i ↦ (i, r - i) := by
      ext ⟨i, j⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, _⟩, rfl⟩ ↦ ⟨i, by omega, rfl, by omega⟩,
        fun ⟨_, _, _, _⟩ ↦ ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩
    rw [hfib, Finset.prod_image fun _ _ _ _ h ↦ congrArg Prod.fst h]
    have hcongr : ∏ i ∈ Finset.range (r + 1), (1 - (X : ℤ⟦X⟧) ^ ((i, r - i).1 + (i, r - i).2 + 1)) =
        ∏ _i ∈ Finset.range (r + 1), (1 - (X : ℤ⟦X⟧) ^ (r + 1)) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi; dsimp only; congr 2; omega
    rw [hcongr, Finset.prod_const, Finset.card_range, ← pow_add,
      Nat.add_sub_of_le (Nat.min_le_left _ _)]
  have hQlow : ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 + M < N),
      (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + M + 1)) = E := by
    rw [← Finset.prod_fiberwise_of_maps_to fun _ hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hlt := Finset.mem_range.mp hr
    by_cases hM : r < M
    · have hempty : ((P.filter fun p : ℕ × ℕ ↦ p.1 + p.2 + M < N).filter
          fun p ↦ p.1 + p.2 + M = r) = ∅ := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.prod_empty, show r + 1 - min (r + 1) M = 0 by omega, pow_zero]
    · have hfib : ((P.filter fun p : ℕ × ℕ ↦ p.1 + p.2 + M < N).filter
          fun p ↦ p.1 + p.2 + M = r) =
          (Finset.range (r - M + 1)).image fun i ↦ (i, r - M - i) := by
        ext ⟨i, j⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _⟩, heq⟩ ↦ ⟨i, by omega, rfl, by omega⟩,
          fun ⟨_, _, _, _⟩ ↦ ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩
      rw [hfib, Finset.prod_image fun _ _ _ _ h ↦ congrArg Prod.fst h]
      have hcongr : ∏ i ∈ Finset.range (r - M + 1),
          (1 - (X : ℤ⟦X⟧) ^ ((i, r - M - i).1 + (i, r - M - i).2 + M + 1)) =
          ∏ _i ∈ Finset.range (r - M + 1), (1 - (X : ℤ⟦X⟧) ^ (r + 1)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi; dsimp only; congr 2; omega
      rw [hcongr, Finset.prod_const, Finset.card_range,
        show r - M + 1 = r + 1 - min (r + 1) M by omega]
  have hS : S = U * V * (S * (D * E)) := by
    calc S = 1 * 1 * S := by ring
      _ = (D * U) * (E * V) * S := by rw [hDU, hEV]
      _ = U * V * (S * (D * E)) := by ring
  have hQpow : (∏ i ∈ Finset.range K, ∏ j ∈ Finset.range K, (1 - (X : ℤ⟦X⟧) ^ (i + j + M + 1))) =
      E * ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 + M < N),
        (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + M + 1)) := by
    rw [← Finset.prod_product',
      ← Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ × ℕ ↦ p.1 + p.2 + M < N), hQlow]
  have hUVE : U * V * (E * ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 + M < N),
        (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + M + 1))) =
      U * ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 + M < N),
        (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + M + 1)) := by
    calc U * V * (E * ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 + M < N),
          (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + M + 1)))
        = U * (E * V) * ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 + M < N),
          (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + M + 1)) := by ring
      _ = U * ∏ p ∈ P.filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 + M < N),
          (1 - (X : ℤ⟦X⟧) ^ (p.1 + p.2 + M + 1)) := by rw [hEV, mul_one]
  rw [h1, hS,
    ← coeff_mul_prod_one_sub_X_pow (U * V * (S * (D * E)))
      (P.filter fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 < N) (fun p ↦ p.1 + p.2 + 1) fun p hp ↦ by
        have := not_lt.mp (Finset.mem_filter.mp hp).2; omega,
    mul_assoc (U * V), mul_assoc S, ← hPlow, Finset.prod_filter_mul_prod_filter_not,
    Finset.prod_product, BoxPlanePartition.sum_pow_volume_mul_prod_one_sub, hQpow, hUVE,
    coeff_mul_prod_one_sub_X_pow U _ _ fun p hp ↦ by
      have := not_lt.mp (Finset.mem_filter.mp hp).2; omega]

private def NonnegSeries (f : ℤ⟦X⟧) : Prop := ∀ k, 0 ≤ coeff k f

private lemma nonnegSeries_one : NonnegSeries (1 : ℤ⟦X⟧) := fun k ↦ by
  rw [coeff_one]; split_ifs <;> norm_num

private lemma nonnegSeries_X_pow (r : ℕ) : NonnegSeries ((X : ℤ⟦X⟧) ^ r) := fun k ↦ by
  rw [coeff_X_pow]; split_ifs <;> norm_num

private lemma nonnegSeries_add {f g : ℤ⟦X⟧} (hf : NonnegSeries f) (hg : NonnegSeries g) :
    NonnegSeries (f + g) := fun k ↦ by rw [map_add]; exact add_nonneg (hf k) (hg k)

private lemma nonnegSeries_mul {f g : ℤ⟦X⟧} (hf : NonnegSeries f) (hg : NonnegSeries g) :
    NonnegSeries (f * g) := fun k ↦ by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

private lemma nonnegSeries_pow {f : ℤ⟦X⟧} (hf : NonnegSeries f) (d : ℕ) :
    NonnegSeries (f ^ d) := by
  induction d with
  | zero => simpa using nonnegSeries_one
  | succ d ih => rw [pow_succ]; exact nonnegSeries_mul ih hf

private lemma nonnegSeries_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧)
    (hf : ∀ i ∈ s, NonnegSeries (f i)) : NonnegSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using nonnegSeries_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonnegSeries_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nonnegSeries_inv_oneSubXPowUnit (r : ℕ) (hr : r ≠ 0) :
    NonnegSeries (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  intro k
  rw [val_inv_oneSubXPowUnit]
  by_cases hdvd : r ∣ k
  · obtain ⟨m, rfl⟩ := hdvd
    rw [coeff_expand_mul r hr]
    simp
  · rw [coeff_expand_of_not_dvd r hr _ hdvd]

private lemma inv_oneSubXPowUnit_sub_one (r : ℕ) (hr : r ≠ 0) :
    (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) - 1 =
      (X : ℤ⟦X⟧) ^ r * (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have h := (oneSubXPowUnit ℤ r hr).mul_inv
  have hv : (1 - (X : ℤ⟦X⟧) ^ r) * (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
    rwa [val_oneSubXPowUnit (R := ℤ) r hr] at h
  have hrw : (1 - (X : ℤ⟦X⟧) ^ r) * (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
      (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) -
        (X : ℤ⟦X⟧) ^ r * (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by ring
  rw [hrw] at hv
  exact sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq' hv)

private lemma nonnegSeries_inv_oneSubXPowUnit_pow_sub_one (r : ℕ) (hr : r ≠ 0) (d : ℕ) :
    NonnegSeries ((((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) ^ d - 1) := by
  set u : ℤ⟦X⟧ := (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  have hu : NonnegSeries u := nonnegSeries_inv_oneSubXPowUnit r hr
  have hsub : NonnegSeries (u - 1) := by
    rw [inv_oneSubXPowUnit_sub_one r hr]; exact nonnegSeries_mul (nonnegSeries_X_pow r) hu
  have hgeom : u ^ d - 1 = (u - 1) * ∑ j ∈ Finset.range d, u ^ j := by
    rw [mul_comm]; exact (geom_sum_mul u d).symm
  rw [hgeom]
  refine nonnegSeries_mul hsub fun k ↦ ?_
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ ↦ nonnegSeries_pow hu j k

private lemma coeff_inv_oneSubXPowUnit_pow_sub_one_le (r : ℕ) (hr : r ≠ 0) (d k : ℕ) :
    coeff k ((((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) ^ d - 1) ≤
      (d : ℤ) * coeff k ((X : ℤ⟦X⟧) ^ r * ((((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) ^ d)) := by
  set u : ℤ⟦X⟧ := (((oneSubXPowUnit ℤ r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  have hu : NonnegSeries u := nonnegSeries_inv_oneSubXPowUnit r hr
  have hgeom : u ^ d - 1 = ∑ j ∈ Finset.range d, (X : ℤ⟦X⟧) ^ r * u ^ (j + 1) := by
    have h1 : u ^ d - 1 = (u - 1) * ∑ j ∈ Finset.range d, u ^ j := by
      rw [mul_comm]; exact (geom_sum_mul u d).symm
    rw [h1, inv_oneSubXPowUnit_sub_one r hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hgeom, map_sum]
  calc ∑ j ∈ Finset.range d, coeff k ((X : ℤ⟦X⟧) ^ r * u ^ (j + 1))
      ≤ ∑ _j ∈ Finset.range d, coeff k ((X : ℤ⟦X⟧) ^ r * u ^ d) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjd : j + 1 ≤ d := Finset.mem_range.mp hj
        have hdiff : (X : ℤ⟦X⟧) ^ r * u ^ d - (X : ℤ⟦X⟧) ^ r * u ^ (j + 1) =
            (X : ℤ⟦X⟧) ^ r * u ^ (j + 1) * (u ^ (d - (j + 1)) - 1) := by
          have hpow : u ^ d = u ^ (j + 1) * u ^ (d - (j + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le hjd]
          rw [hpow]; ring
        have hnn : 0 ≤ coeff k ((X : ℤ⟦X⟧) ^ r * u ^ d - (X : ℤ⟦X⟧) ^ r * u ^ (j + 1)) := by
          rw [hdiff]
          exact nonnegSeries_mul (nonnegSeries_mul (nonnegSeries_X_pow r) (nonnegSeries_pow hu _))
            (nonnegSeries_inv_oneSubXPowUnit_pow_sub_one r hr _) k
        rw [map_sub] at hnn; linarith
    _ = (d : ℤ) * coeff k ((X : ℤ⟦X⟧) ^ r * u ^ d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma coeff_prod_sub_le_sum {ι : Type*} (s : Finset ι)
    (b a : ι → ℤ⟦X⟧) (c : ι → ℤ⟦X⟧)
    (hb : ∀ i ∈ s, NonnegSeries (b i))
    (ha : ∀ i ∈ s, NonnegSeries (a i))
    (ha1 : ∀ i ∈ s, NonnegSeries (a i - 1))
    (hca : ∀ i ∈ s, ∀ k, coeff k (a i - 1) ≤ coeff k (c i * a i)) :
    ∀ k, coeff k (∏ i ∈ s, (b i * a i) - ∏ i ∈ s, b i) ≤
      coeff k (∑ i ∈ s, c i * ∏ j ∈ s, (b j * a j)) := by
  classical
  induction s using Finset.induction with
  | empty => intro k; simp
  | insert x t hx ih =>
    intro k
    have hbt : NonnegSeries (∏ i ∈ t, b i) :=
      nonnegSeries_prod t b fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hbat : NonnegSeries (∏ i ∈ t, (b i * a i)) :=
      nonnegSeries_prod t _ fun i hi ↦
        nonnegSeries_mul (hb i (Finset.mem_insert_of_mem hi)) (ha i (Finset.mem_insert_of_mem hi))
    have hbx : NonnegSeries (b x) := hb x (Finset.mem_insert_self x t)
    have hax1 : NonnegSeries (a x - 1) := ha1 x (Finset.mem_insert_self x t)
    have hsplit : ∏ i ∈ insert x t, (b i * a i) - ∏ i ∈ insert x t, b i =
        b x * (∏ i ∈ t, (b i * a i)) * (a x - 1) +
        b x * (∏ i ∈ t, (b i * a i) - ∏ i ∈ t, b i) := by
      rw [Finset.prod_insert hx, Finset.prod_insert hx]; ring
    have hstep1 : coeff k (b x * (∏ i ∈ t, (b i * a i)) * (a x - 1)) ≤
        coeff k (c x * ∏ j ∈ insert x t, (b j * a j)) := by
      have hmul_le : coeff k (b x * (∏ i ∈ t, (b i * a i)) * (a x - 1)) ≤
          coeff k (b x * (∏ i ∈ t, (b i * a i)) * (c x * a x)) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hca x (Finset.mem_insert_self x t) p.2)
          (nonnegSeries_mul hbx hbat p.1)
      have heq : b x * (∏ i ∈ t, (b i * a i)) * (c x * a x) =
          c x * ∏ j ∈ insert x t, (b j * a j) := by
        rw [Finset.prod_insert hx]; ring
      rwa [heq] at hmul_le
    have hstep2 : coeff k (b x * (∏ i ∈ t, (b i * a i) - ∏ i ∈ t, b i)) ≤
        coeff k (∑ i ∈ t, c i * ∏ j ∈ insert x t, (b j * a j)) := by
      have h1 : coeff k (b x * (∏ i ∈ t, (b i * a i) - ∏ i ∈ t, b i)) ≤
          coeff k (b x * ∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j)) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (ih (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hca i (Finset.mem_insert_of_mem hi)) p.2) (hbx p.1)
      have hci_nn : ∀ i ∈ t, NonnegSeries (c i * a i) := fun i hi m ↦
        (ha1 i (Finset.mem_insert_of_mem hi) m).trans (hca i (Finset.mem_insert_of_mem hi) m)
      have h2 : coeff k (b x * ∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j)) ≤
          coeff k (b x * a x * ∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j)) := by
        have hdiff : b x * a x * (∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j)) -
            b x * (∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j)) =
            b x * (a x - 1) * (∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j)) := by ring
        have hsum_nn : NonnegSeries (∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j)) := by
          intro m
          rw [map_sum]
          refine Finset.sum_nonneg fun i hi ↦ ?_
          have hfac : c i * ∏ j ∈ t, (b j * a j) =
              (c i * a i) * (b i * ∏ j ∈ t.erase i, (b j * a j)) := by
            rw [← Finset.mul_prod_erase t _ hi]; ring
          rw [hfac]
          exact nonnegSeries_mul (hci_nn i hi)
            (nonnegSeries_mul (hb i (Finset.mem_insert_of_mem hi))
              (nonnegSeries_prod _ _ fun j hj ↦
                nonnegSeries_mul (hb j (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hj)))
                  (ha j (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hj))))) m
        have hnn := nonnegSeries_mul (nonnegSeries_mul hbx hax1) hsum_nn k
        rw [← hdiff, map_sub] at hnn
        linarith
      have h3 : b x * a x * ∑ i ∈ t, c i * ∏ j ∈ t, (b j * a j) =
          ∑ i ∈ t, c i * ∏ j ∈ insert x t, (b j * a j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_insert hx]; ring
      exact h1.trans (h3 ▸ h2)
    rw [hsplit, map_add, Finset.sum_insert hx, map_add]
    exact add_le_add hstep1 hstep2

/-- Tail bound on plane partitions of $n$ with largest part strictly exceeding $M$. -/
theorem card_largestPart_gt_le_sum (n M : ℕ) :
    Nat.card {π : PlanePartitionOf n // M < largestPart π.1} ≤
      ∑ r ∈ Finset.Ioc M n, (r - M) * planePartitionCount (n - r) := by
  classical
  have hpart : Nat.card {π : PlanePartitionOf n // largestPart π.1 ≤ M} +
      Nat.card {π : PlanePartitionOf n // M < largestPart π.1} = planePartitionCount n := by
    rw [planePartitionCount_def]
    have : Fintype (PlanePartitionOf n) := Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.filter fun π : PlanePartitionOf n ↦ largestPart π.1 ≤ M)
        (Finset.univ.filter fun π : PlanePartitionOf n ↦ M < largestPart π.1) := by
      rw [Finset.disjoint_filter]; intro π _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext π
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  set u : ℕ → ℤ⟦X⟧ := fun r ↦
    (((oneSubXPowUnit ℤ (r + 1) (Nat.succ_ne_zero r))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  set b : ℕ → ℤ⟦X⟧ := fun r ↦ u r ^ (min (r + 1) M)
  set a : ℕ → ℤ⟦X⟧ := fun r ↦ u r ^ (r + 1 - min (r + 1) M)
  set c : ℕ → ℤ⟦X⟧ := fun r ↦ C ((r + 1 - min (r + 1) M : ℕ) : ℤ) * (X : ℤ⟦X⟧) ^ (r + 1)
  have hQ : ∏ r ∈ Finset.range n, (b r * a r) =
      ∏ r ∈ Finset.range n,
        (((oneSubXPowUnit ℤ (r + 1) (Nat.succ_ne_zero r))⁻¹ ^ (r + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp only [b, a, u]
    rw [← pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _), Units.val_pow_eq_pow_val]
  have hG : ∏ r ∈ Finset.range n, b r =
      ∏ r ∈ Finset.range n,
        (((oneSubXPowUnit ℤ (r + 1) (Nat.succ_ne_zero r))⁻¹ ^ (min (r + 1) M) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp only [b, u]; rw [Units.val_pow_eq_pow_val]
  have hQn_coeff : ∀ k ≤ n, coeff k (∏ r ∈ Finset.range n, (b r * a r)) =
      (planePartitionCount k : ℤ) := by
    intro k hk
    rw [hQ, ← coeff_macMahonSeries_eq_coeff_prod hk, ← macMahon_generating_function ℤ,
      PlanePartition.coeff_generatingSeries, planePartitionCount_def]
  have hGn_coeff : coeff n (∏ r ∈ Finset.range n, b r) =
      (Nat.card {π : PlanePartitionOf n // largestPart π.1 ≤ M} : ℤ) := by
    rw [hG, ← card_largestPart_le_eq_coeff_prod n M n le_rfl]
  have hle_int : (Nat.card {π : PlanePartitionOf n // M < largestPart π.1} : ℤ) ≤
      coeff n (∑ r ∈ Finset.range n, c r * ∏ j ∈ Finset.range n, (b j * a j)) := by
    have hdiff : (Nat.card {π : PlanePartitionOf n // M < largestPart π.1} : ℤ) =
        coeff n (∏ r ∈ Finset.range n, (b r * a r) - ∏ r ∈ Finset.range n, b r) := by
      rw [map_sub, hQn_coeff n le_rfl, hGn_coeff]
      omega
    rw [hdiff]
    refine coeff_prod_sub_le_sum (Finset.range n) b a c
      (fun r _ ↦ nonnegSeries_pow (nonnegSeries_inv_oneSubXPowUnit _ _) _)
      (fun r _ ↦ nonnegSeries_pow (nonnegSeries_inv_oneSubXPowUnit _ _) _)
      (fun r _ ↦ nonnegSeries_inv_oneSubXPowUnit_pow_sub_one _ _ _)
      (fun r _ k ↦ ?_) n
    dsimp only [a, c, u]
    rw [mul_assoc, coeff_C_mul]
    exact coeff_inv_oneSubXPowUnit_pow_sub_one_le (r + 1) (Nat.succ_ne_zero r) _ k
  have hrhs : coeff n (∑ r ∈ Finset.range n, c r * ∏ j ∈ Finset.range n, (b j * a j)) =
      ((∑ r ∈ Finset.Ioc M n, (r - M) * planePartitionCount (n - r) : ℕ) : ℤ) := by
    rw [map_sum]
    have hterm : ∀ r ∈ Finset.range n,
        coeff n (c r * ∏ j ∈ Finset.range n, (b j * a j)) =
          ((r + 1 - min (r + 1) M : ℕ) : ℤ) * (planePartitionCount (n - (r + 1)) : ℤ) := by
      intro r hr
      have hrn : r + 1 ≤ n := Finset.mem_range.mp hr
      dsimp only [c]
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul' _ (r + 1) n,
        ite_eq_left_iff.mpr (fun h ↦ absurd hrn h), hQn_coeff _ (Nat.sub_le n _)]
    rw [Finset.sum_congr rfl hterm, Nat.cast_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun r ↦ M < r + 1)]
    have hzero : ∑ r ∈ (Finset.range n).filter (fun r ↦ ¬ M < r + 1),
        ((r + 1 - min (r + 1) M : ℕ) : ℤ) * (planePartitionCount (n - (r + 1)) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hle : r + 1 ≤ M := not_lt.mp (Finset.mem_filter.mp hr).2
      rw [min_eq_left hle, Nat.sub_self]; simp
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hr ⊢
      exact ⟨hr.2, hr.1⟩
    · intro r₁ _ r₂ _ h; omega
    · intro r hr
      simp only [Finset.mem_Ioc] at hr
      refine ⟨r - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [Nat.cast_mul, min_eq_right (le_of_lt hr.2)]
  exact Int.ofNat_le.mp (hle_int.trans_eq hrhs)

/-- Upper tail bound on the probability that $X_{m,n} > 0$ for $m \ge 0$. -/
theorem planeProb_largeConjugateTraceParts_pos_le {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    planeProb n (fun π ↦ 0 < largeConjugateTraceParts m π) ≤
      (∑ r ∈ Finset.Ioc ⌊m⌋₊ n,
        ((r - ⌊m⌋₊ : ℕ) : ℝ) * (planePartitionCount (n - r) : ℝ)) /
      (planePartitionCount n : ℝ) := by
  rw [planeProb_def]
  have heqv : {π : PlanePartitionOf n // 0 < largeConjugateTraceParts m π.1} ≃
      {π : PlanePartitionOf n // ⌊m⌋₊ < largestPart π.1} :=
    Equiv.subtypeEquivRight fun π ↦ by
      rw [Nat.pos_iff_ne_zero, ne_eq, largeConjugateTraceParts_eq_zero_iff_largestPart_le hm,
        not_le, Nat.floor_lt hm]
  rw [Nat.card_congr heqv]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hcast : (Nat.card {π : PlanePartitionOf n // ⌊m⌋₊ < largestPart π.1} : ℝ) ≤
      ((∑ r ∈ Finset.Ioc ⌊m⌋₊ n, (r - ⌊m⌋₊) * planePartitionCount (n - r) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_largestPart_gt_le_sum n ⌊m⌋₊)
  simpa only [Nat.cast_sum, Nat.cast_mul] using hcast

/-- Complementary probability identity for the events $\{X_{m,n} = 0\}$ and $\{X_{m,n} > 0\}$. -/
theorem planeProb_largeConjugateTraceParts_eq_zero_add_pos {n : ℕ}
    (hn : 0 < planePartitionCount n) (m : ℝ) :
    planeProb n (fun π ↦ largeConjugateTraceParts m π = 0) +
      planeProb n (fun π ↦ 0 < largeConjugateTraceParts m π) = 1 := by
  classical
  rw [planeProb_def, planeProb_def, ← add_div]
  have hsum : Nat.card {π : PlanePartitionOf n // largeConjugateTraceParts m π.1 = 0} +
      Nat.card {π : PlanePartitionOf n // 0 < largeConjugateTraceParts m π.1} =
      planePartitionCount n := by
    rw [planePartitionCount_def]
    have : Fintype (PlanePartitionOf n) := Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdisj : Disjoint
        (Finset.univ.filter fun π : PlanePartitionOf n ↦ largeConjugateTraceParts m π.1 = 0)
        (Finset.univ.filter fun π : PlanePartitionOf n ↦ 0 < largeConjugateTraceParts m π.1) := by
      rw [Finset.disjoint_filter]; intro π _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext π
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Nat.cast_add, hsum, div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]

/-! ### Refutations of claimed generating-function identities and non-vacuity witnesses -/

/-- Formal inverse geometric power series $(1 - c X^d)^{-1} = \sum_{m \ge 0} c^m X^{dm}$. -/
noncomputable def invOneSubCXPow (c : ℚ) (d : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun t ↦ if d ∣ t then c ^ (t / d) else 0

/-- Definitional expansion of `invOneSubCXPow`. -/
theorem invOneSubCXPow_def (c : ℚ) (d : ℕ) :
    invOneSubCXPow c d = PowerSeries.mk fun t ↦ if d ∣ t then c ^ (t / d) else 0 := by rfl

/-- Coefficient evaluation of `invOneSubCXPow`. -/
@[simp] theorem coeff_invOneSubCXPow (c : ℚ) (d t : ℕ) :
    PowerSeries.coeff t (invOneSubCXPow c d) = if d ∣ t then c ^ (t / d) else 0 := by
  rw [invOneSubCXPow_def, PowerSeries.coeff_mk]

/-- Exact multiplicative inverse identity $(1 - c X^d) \cdot \mathrm{invOneSubCXPow}(c, d) = 1$
for every $d > 0$. -/
theorem one_sub_C_mul_X_pow_mul_invOneSubCXPow (c : ℚ) {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.C c * PowerSeries.X ^ d) * invOneSubCXPow c d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_invOneSubCXPow, coeff_one]
  by_cases hlt : n < d
  · rw [coeff_X_pow_mul' _ d n, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt),
      mul_zero, sub_zero]
    by_cases hn : n = 0
    · subst hn; simp
    · have hndvd : ¬ d ∣ n := fun h ↦ by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h; omega
      simp [hn, hndvd]
  · have hle : d ≤ n := not_lt.mp hlt
    have hn : n ≠ 0 := by omega
    rw [coeff_X_pow_mul' _ d n, ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
      coeff_invOneSubCXPow, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hdvd_iff : d ∣ n ↔ d ∣ (n - d) :=
      ⟨fun h ↦ Nat.dvd_sub h dvd_rfl,
        fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [mul_add, mul_one, ← hk, Nat.sub_add_cancel hle]⟩⟩
    by_cases hdvd : d ∣ n
    · have hdvd' : d ∣ (n - d) := hdvd_iff.mp hdvd
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hdvd' h)]
      have hdiv : n / d = (n - d) / d + 1 := Nat.div_eq_sub_div hd hle
      rw [hdiv, pow_succ']; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hdvd_iff.not.mp hdvd))]; ring

private lemma invOneSubCXPow_zero {d : ℕ} (hd : 0 < d) : invOneSubCXPow 0 d = 1 := by
  ext t
  rw [coeff_invOneSubCXPow, coeff_one]
  by_cases ht : t = 0
  · subst ht; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    split_ifs with hdvd
    · have hpos : 0 < t / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hdvd) hd
      exact zero_pow (Nat.pos_iff_ne_zero.mp hpos)
    · rfl

/-- Left-hand side coefficient of the claimed bounded multivariate generating function:
$\sum_{\pi \in \Omega(n), R(\pi) \le r, L(\pi) \le l} \prod_{k=1}^n y_k^{Y_{k,n}(\pi)}$. -/
noncomputable def lemma1LHS (r l n : ℕ) (y : ℕ → ℚ) : ℚ :=
  ∑ π ∈ (Set.toFinite
      {π : PlanePartitionOf n | numRows π.1 ≤ r ∧ largestPart π.1 ≤ l}).toFinset,
    ∏ k ∈ Finset.Icc 1 n, (y k) ^ partCountAtLevel k π.1

/-- Definitional expansion of `lemma1LHS`. -/
theorem lemma1LHS_def (r l n : ℕ) (y : ℕ → ℚ) :
    lemma1LHS r l n y =
      ∑ π ∈ (Set.toFinite
          {π : PlanePartitionOf n | numRows π.1 ≤ r ∧ largestPart π.1 ≤ l}).toFinset,
        ∏ k ∈ Finset.Icc 1 n, (y k) ^ partCountAtLevel k π.1 := by rfl

/-- Right-hand side coefficient of the claimed bounded multivariate generating function as stated:
$[x^n] \prod_{k=1}^l \prod_{j=1}^r (1 - y_j x^{k+j-1})^{-1}$. -/
noncomputable def lemma1RHS (r l n : ℕ) (y : ℕ → ℚ) : ℚ :=
  PowerSeries.coeff n
    (∏ k ∈ Finset.Icc 1 l, ∏ j ∈ Finset.Icc 1 r, invOneSubCXPow (y j) (k + j - 1))

/-- Definitional expansion of `lemma1RHS`. -/
theorem lemma1RHS_def (r l n : ℕ) (y : ℕ → ℚ) :
    lemma1RHS r l n y =
      PowerSeries.coeff n
        (∏ k ∈ Finset.Icc 1 l, ∏ j ∈ Finset.Icc 1 r, invOneSubCXPow (y j) (k + j - 1)) := by rfl

/-- Right-hand side coefficient with swapped index $y_k$ in place of $y_j$:
$[x^n] \prod_{k=1}^l \prod_{j=1}^r (1 - y_k x^{k+j-1})^{-1}$. -/
noncomputable def lemma1RHSIndexSwapped (r l n : ℕ) (y : ℕ → ℚ) : ℚ :=
  PowerSeries.coeff n
    (∏ k ∈ Finset.Icc 1 l, ∏ j ∈ Finset.Icc 1 r, invOneSubCXPow (y k) (k + j - 1))

/-- Definitional expansion of `lemma1RHSIndexSwapped`. -/
theorem lemma1RHSIndexSwapped_def (r l n : ℕ) (y : ℕ → ℚ) :
    lemma1RHSIndexSwapped r l n y =
      PowerSeries.coeff n
        (∏ k ∈ Finset.Icc 1 l, ∏ j ∈ Finset.Icc 1 r, invOneSubCXPow (y k) (k + j - 1)) := by rfl

private def singleEntry (a : ℕ) : PlanePartition where
  entry i j := if i = 0 ∧ j = 0 then a else 0
  antitone := by intro i₁ i₂ j₁ j₂ hi hj; split_ifs <;> omega
  finite_support := by
    refine ((Finset.range 1 ×ˢ Finset.range 1).finite_toSet).subset ?_
    rintro ⟨i, j⟩ h
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h ⊢
    split_ifs at h <;> omega

private lemma singleEntry_apply (a i j : ℕ) :
    singleEntry a i j = if i = 0 ∧ j = 0 then a else 0 := rfl

private lemma volume_singleEntry (a : ℕ) : (singleEntry a).volume = a := by
  rw [PlanePartition.volume_def]
  by_cases ha : a = 0
  · subst ha
    have hs : (singleEntry 0).support = ∅ := by
      ext ⟨i, j⟩; simp [PlanePartition.mem_support, singleEntry_apply]
    rw [hs]; simp
  · have hs : (singleEntry a).support = {(0, 0)} := by
      ext ⟨i, j⟩; simp [PlanePartition.mem_support, singleEntry_apply, ha]
    rw [hs]; simp [singleEntry_apply]

private def twoByOneRow (a : ℕ) : PlanePartition where
  entry i j := if i = 0 ∧ j ≤ 1 then a else 0
  antitone := by intro i₁ i₂ j₁ j₂ hi hj; split_ifs <;> omega
  finite_support := by
    refine ((Finset.range 1 ×ˢ Finset.range 2).finite_toSet).subset ?_
    rintro ⟨i, j⟩ h
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h ⊢
    split_ifs at h <;> omega

private lemma twoByOneRow_apply (a i j : ℕ) :
    twoByOneRow a i j = if i = 0 ∧ j ≤ 1 then a else 0 := rfl

private lemma volume_twoByOneRow (a : ℕ) : (twoByOneRow a).volume = 2 * a := by
  rw [PlanePartition.volume_def]
  by_cases ha : a = 0
  · subst ha
    have hs : (twoByOneRow 0).support = ∅ := by
      ext ⟨i, j⟩; simp [PlanePartition.mem_support, twoByOneRow_apply]
    rw [hs]; simp
  · have hs : (twoByOneRow a).support = {(0, 0), (0, 1)} := by
      ext ⟨i, j⟩
      simp only [PlanePartition.mem_support, twoByOneRow_apply,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      split_ifs <;> omega
    rw [hs]; simp [twoByOneRow_apply]; ring

private def twoByOneCol (a : ℕ) : PlanePartition where
  entry i j := if i ≤ 1 ∧ j = 0 then a else 0
  antitone := by intro i₁ i₂ j₁ j₂ hi hj; split_ifs <;> omega
  finite_support := by
    refine ((Finset.range 2 ×ˢ Finset.range 1).finite_toSet).subset ?_
    rintro ⟨i, j⟩ h
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h ⊢
    split_ifs at h <;> omega

private lemma twoByOneCol_apply (a i j : ℕ) :
    twoByOneCol a i j = if i ≤ 1 ∧ j = 0 then a else 0 := rfl

private lemma volume_twoByOneCol (a : ℕ) : (twoByOneCol a).volume = 2 * a := by
  rw [PlanePartition.volume_def]
  by_cases ha : a = 0
  · subst ha
    have hs : (twoByOneCol 0).support = ∅ := by
      ext ⟨i, j⟩; simp [PlanePartition.mem_support, twoByOneCol_apply]
    rw [hs]; simp
  · have hs : (twoByOneCol a).support = {(0, 0), (1, 0)} := by
      ext ⟨i, j⟩
      simp only [PlanePartition.mem_support, twoByOneCol_apply,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      split_ifs <;> omega
    rw [hs]; simp [twoByOneCol_apply]; ring

/-- Refutation of the claimed bounded multivariate generating function as stated: at
$r = 2, l = 1, n = 2$ and $y_k = \mathbf{1}_{k=2}$, the left-hand side is $0$ while the
right-hand side is $1$. -/
theorem refute_lemma1_as_stated :
    ¬ ∀ (r l n : ℕ) (y : ℕ → ℚ), 1 ≤ r → 1 ≤ l → 1 ≤ n →
      lemma1LHS r l n y = lemma1RHS r l n y := by
  intro h
  set y : ℕ → ℚ := fun k ↦ if k = 2 then 1 else 0
  have heq := h 2 1 2 y (by omega) (by omega) (by omega)
  have hlhs : lemma1LHS 2 1 2 y = 0 := by
    rw [lemma1LHS_def]
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    rw [Set.Finite.mem_toFinset] at hπ
    have hL : π.1 0 0 ≤ 1 := (largestPart_def π.1) ▸ hπ.2
    have hpos : 0 < π.1 0 0 := by
      by_contra h0
      have hzero : π.1 0 0 = 0 := by omega
      have hsupp : π.1.support = ∅ := by
        ext ⟨i, j⟩
        simp only [PlanePartition.mem_support, Finset.notMem_empty, iff_false, not_not]
        have hle : π.1 i j ≤ π.1 0 0 := π.1.antitone (Nat.zero_le i) (Nat.zero_le j)
        omega
      have hvol := π.2
      rw [PlanePartition.volume_def, hsupp, Finset.sum_empty] at hvol
      omega
    have h00 : π.1 0 0 = 1 := by omega
    have hpc : 0 < partCountAtLevel 1 π.1 := by
      rw [partCountAtLevel_def, Finset.card_pos]
      exact ⟨(0, 0), Finset.mem_filter.mpr
        ⟨PlanePartition.mem_support.mpr (by dsimp only; omega), h00, le_rfl⟩⟩
    refine Finset.prod_eq_zero (i := 1) (by decide) ?_
    simp [y, zero_pow (Nat.pos_iff_ne_zero.mp hpc)]
  have hrhs : lemma1RHS 2 1 2 y = 1 := by
    rw [lemma1RHS_def]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc1, hIcc2, Finset.prod_singleton, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [y, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rw [invOneSubCXPow_zero (by omega), one_mul, coeff_invOneSubCXPow]
    norm_num
  rw [hlhs, hrhs] at heq
  norm_num at heq

/-- Refutation of the index-corrected bounded multivariate generating function (with $y_k$ in place
of $y_j$): at $r = 2, l = 2, n = 4$ and $y_k = \mathbf{1}_{k=2}$, the left-hand side is at least
$2$ while the right-hand side is $1$. -/
theorem refute_lemma1_index_corrected :
    ¬ ∀ (r l n : ℕ) (y : ℕ → ℚ), 1 ≤ r → 1 ≤ l → 1 ≤ n →
      lemma1LHS r l n y = lemma1RHSIndexSwapped r l n y := by
  classical
  intro h
  set y : ℕ → ℚ := fun k ↦ if k = 2 then 1 else 0
  have heq := h 2 2 4 y (by omega) (by omega) (by omega)
  let π₁ : PlanePartitionOf 4 := ⟨twoByOneRow 2, by rw [volume_twoByOneRow]⟩
  let π₂ : PlanePartitionOf 4 := ⟨twoByOneCol 2, by rw [volume_twoByOneCol]⟩
  have hne : π₁ ≠ π₂ := by
    intro heq'
    have hval := congrArg (fun p : PlanePartitionOf 4 ↦ p.1 0 1) heq'
    simp [π₁, π₂, twoByOneRow_apply, twoByOneCol_apply] at hval
  have hmem₁ : numRows π₁.1 ≤ 2 ∧ largestPart π₁.1 ≤ 2 := by
    refine ⟨?_, by simp [π₁, largestPart_def, twoByOneRow_apply]⟩
    rw [numRows_def]
    calc ((Finset.range (π₁.1.volume + 1)).filter fun i ↦ 0 < π₁.1 i 0).card
        ≤ ({0} : Finset ℕ).card := Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
          rcases hi with ⟨_, hi⟩
          change 0 < twoByOneRow 2 i 0 at hi
          rw [twoByOneRow_apply] at hi
          split_ifs at hi <;> omega
      _ ≤ 2 := by decide
  have hmem₂ : numRows π₂.1 ≤ 2 ∧ largestPart π₂.1 ≤ 2 := by
    refine ⟨?_, by simp [π₂, largestPart_def, twoByOneCol_apply]⟩
    rw [numRows_def]
    calc ((Finset.range (π₂.1.volume + 1)).filter fun i ↦ 0 < π₂.1 i 0).card
        ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with ⟨_, hi⟩
          change 0 < twoByOneCol 2 i 0 at hi
          rw [twoByOneCol_apply] at hi
          split_ifs at hi <;> omega
      _ ≤ 2 := by decide
  have hterm₁ : ∏ k ∈ Finset.Icc 1 4, (y k) ^ partCountAtLevel k π₁.1 = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    by_cases hk2 : k = 2
    · subst hk2; simp [y]
    · have hpc : partCountAtLevel k π₁.1 = 0 := by
        rw [partCountAtLevel_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp ⟨heqk, _⟩
        rw [PlanePartition.mem_support] at hp
        change twoByOneRow 2 p.1 p.2 ≠ 0 at hp
        change twoByOneRow 2 p.1 p.2 = k at heqk
        rw [twoByOneRow_apply] at hp heqk
        split_ifs at hp heqk <;> omega
      rw [hpc, pow_zero]
  have hterm₂ : ∏ k ∈ Finset.Icc 1 4, (y k) ^ partCountAtLevel k π₂.1 = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    by_cases hk2 : k = 2
    · subst hk2; simp [y]
    · have hpc : partCountAtLevel k π₂.1 = 0 := by
        rw [partCountAtLevel_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp ⟨heqk, _⟩
        rw [PlanePartition.mem_support] at hp
        change twoByOneCol 2 p.1 p.2 ≠ 0 at hp
        change twoByOneCol 2 p.1 p.2 = k at heqk
        rw [twoByOneCol_apply] at hp heqk
        split_ifs at hp heqk <;> omega
      rw [hpc, pow_zero]
  have hlhs_ge : (2 : ℚ) ≤ lemma1LHS 2 2 4 y := by
    rw [lemma1LHS_def]
    set S := (Set.toFinite
      {π : PlanePartitionOf 4 | numRows π.1 ≤ 2 ∧ largestPart π.1 ≤ 2}).toFinset
    have hsub : ({π₁, π₂} : Finset (PlanePartitionOf 4)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Set.Finite.mem_toFinset]
      rcases hx with rfl | rfl <;> assumption
    have hnn : ∀ π ∈ S, π ∉ ({π₁, π₂} : Finset (PlanePartitionOf 4)) →
        (0 : ℚ) ≤ ∏ k ∈ Finset.Icc 1 4, (y k) ^ partCountAtLevel k π.1 := fun π _ _ ↦
      Finset.prod_nonneg fun k _ ↦ pow_nonneg (by dsimp only [y]; split_ifs <;> norm_num) _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    rw [Finset.sum_pair hne, hterm₁, hterm₂] at hle
    norm_num at hle; exact hle
  have hrhs : lemma1RHSIndexSwapped 2 2 4 y = 1 := by
    rw [lemma1RHSIndexSwapped_def]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [y, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rw [invOneSubCXPow_zero (by omega), invOneSubCXPow_zero (by omega), one_mul, one_mul,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_invOneSubCXPow]
  linarith

/-- Left-hand side coefficient of the claimed unbounded multivariate generating function:
$\sum_{\pi \in \Omega(n)} \prod_{k=1}^n y_k^{Y_{k,n}(\pi)}$. -/
noncomputable def eqGffLHS (n : ℕ) (y : ℕ → ℚ) : ℚ :=
  ∑ π ∈ (Set.toFinite (Set.univ : Set (PlanePartitionOf n))).toFinset,
    ∏ k ∈ Finset.Icc 1 n, (y k) ^ partCountAtLevel k π.1

/-- Definitional expansion of `eqGffLHS`. -/
theorem eqGffLHS_def (n : ℕ) (y : ℕ → ℚ) :
    eqGffLHS n y =
      ∑ π ∈ (Set.toFinite (Set.univ : Set (PlanePartitionOf n))).toFinset,
        ∏ k ∈ Finset.Icc 1 n, (y k) ^ partCountAtLevel k π.1 := by rfl

/-- Right-hand side coefficient of the claimed unbounded multivariate generating function:
$[x^n] \prod_{j=1}^n (1 - y_j x^j)^{-j}$. -/
noncomputable def eqGffRHS (n : ℕ) (y : ℕ → ℚ) : ℚ :=
  PowerSeries.coeff n (∏ j ∈ Finset.Icc 1 n, (invOneSubCXPow (y j) j) ^ j)

/-- Definitional expansion of `eqGffRHS`. -/
theorem eqGffRHS_def (n : ℕ) (y : ℕ → ℚ) :
    eqGffRHS n y =
      PowerSeries.coeff n (∏ j ∈ Finset.Icc 1 n, (invOneSubCXPow (y j) j) ^ j) := by rfl

/-- Refutation of the claimed unbounded multivariate generating function: at $n = 2$ and
$y_k = \mathbf{1}_{k=2}$, the left-hand side is $1$ while the right-hand side is $2$. -/
theorem refute_eq_gff :
    ¬ ∀ (n : ℕ) (y : ℕ → ℚ), 1 ≤ n → eqGffLHS n y = eqGffRHS n y := by
  intro h
  set y : ℕ → ℚ := fun k ↦ if k = 2 then 1 else 0
  have heq := h 2 y (by omega)
  let π₀ : PlanePartitionOf 2 := ⟨singleEntry 2, volume_singleEntry 2⟩
  have hsingle : ∀ π : PlanePartitionOf 2,
      ∏ k ∈ Finset.Icc 1 2, (y k) ^ partCountAtLevel k π.1 ≠ 0 → π = π₀ := by
    intro π hne
    have h00_ne_one : π.1 0 0 ≠ 1 := by
      intro h1
      have hpc : 0 < partCountAtLevel 1 π.1 := by
        rw [partCountAtLevel_def, Finset.card_pos]
        exact ⟨(0, 0), Finset.mem_filter.mpr
          ⟨PlanePartition.mem_support.mpr (by dsimp only; omega), h1, le_rfl⟩⟩
      exact hne (Finset.prod_eq_zero (i := 1) (by decide)
        (by simp [y, zero_pow (Nat.pos_iff_ne_zero.mp hpc)]))
    have h00_pos : 0 < π.1 0 0 := by
      by_contra h0
      have hzero : π.1 0 0 = 0 := by omega
      have hsupp : π.1.support = ∅ := by
        ext ⟨i, j⟩
        simp only [PlanePartition.mem_support, Finset.notMem_empty, iff_false, not_not]
        have hle : π.1 i j ≤ π.1 0 0 := π.1.antitone (Nat.zero_le i) (Nat.zero_le j)
        omega
      have hvol := π.2
      rw [PlanePartition.volume_def, hsupp, Finset.sum_empty] at hvol; omega
    have h00_le : π.1 0 0 ≤ 2 := by
      have := entry_le_volume π.1 0 0; rw [π.2] at this; exact this
    have h00 : π.1 0 0 = 2 := by omega
    apply Subtype.ext
    rw [PlanePartition.ext_iff_apply]
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩; simp [π₀, singleEntry_apply, h00]
    · simp only [π₀, singleEntry_apply, hij, ↓reduceIte]
      by_contra hnz
      have hmem0 : (0, 0) ∈ π.1.support :=
        PlanePartition.mem_support.mpr (by dsimp only; omega)
      have hmem : (i, j) ∈ π.1.support := PlanePartition.mem_support.mpr hnz
      have hne0 : (0, 0) ≠ (i, j) :=
        fun heq' ↦ hij ⟨(Prod.mk.inj heq').1.symm, (Prod.mk.inj heq').2.symm⟩
      have hsub : ({(0, 0), (i, j)} : Finset (ℕ × ℕ)) ⊆ π.1.support :=
        Finset.insert_subset_iff.mpr ⟨hmem0, Finset.singleton_subset_iff.mpr hmem⟩
      have hsum := Finset.sum_le_sum_of_subset (f := fun p : ℕ × ℕ ↦ π.1 p.1 p.2) hsub
      rw [Finset.sum_pair hne0, ← PlanePartition.volume_def, π.2] at hsum
      dsimp only at hsum
      have hij_pos : 0 < π.1 i j := Nat.pos_of_ne_zero hnz
      omega
  have hlhs : eqGffLHS 2 y = 1 := by
    rw [eqGffLHS_def, Finset.sum_eq_single π₀]
    · refine Finset.prod_eq_one fun k _ ↦ ?_
      by_cases hk2 : k = 2
      · subst hk2; simp [y]
      · have hpc : partCountAtLevel k π₀.1 = 0 := by
          rw [partCountAtLevel_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp ⟨heqk, _⟩
          rw [PlanePartition.mem_support] at hp
          change singleEntry 2 p.1 p.2 ≠ 0 at hp
          change singleEntry 2 p.1 p.2 = k at heqk
          rw [singleEntry_apply] at hp heqk
          split_ifs at hp heqk <;> omega
        rw [hpc, pow_zero]
    · intro π _ hne
      by_contra hnz
      exact hne (hsingle π hnz)
    · intro hnot
      exact absurd (by rw [Set.Finite.mem_toFinset]; trivial) hnot
  have hrhs : eqGffRHS 2 y = 2 := by
    rw [eqGffRHS_def]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [y, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rw [invOneSubCXPow_zero (by omega), pow_one, one_mul, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_invOneSubCXPow]
    norm_num
  rw [hlhs, hrhs] at heq
  norm_num at heq

/-- Left-hand side coefficient of the claimed generating function for $X_{m,n}$:
$\sum_{\pi \in \Omega(n)} y^{X_{m,n}(\pi)}$. -/
noncomputable def eqXgfLHS (n : ℕ) (m : ℝ) (y : ℚ) : ℚ :=
  ∑ π ∈ (Set.toFinite (Set.univ : Set (PlanePartitionOf n))).toFinset,
    y ^ largeConjugateTraceParts m π.1

/-- Definitional expansion of `eqXgfLHS`. -/
theorem eqXgfLHS_def (n : ℕ) (m : ℝ) (y : ℚ) :
    eqXgfLHS n m y =
      ∑ π ∈ (Set.toFinite (Set.univ : Set (PlanePartitionOf n))).toFinset,
        y ^ largeConjugateTraceParts m π.1 := by rfl

/-- Right-hand side coefficient of the claimed generating function for $X_{m,n}$:
$[x^n] \prod_{1 \le j \le m} (1 - x^j)^{-j} \prod_{m < j \le n} (1 - y x^j)^{-j}$. -/
noncomputable def eqXgfRHS (n : ℕ) (m : ℝ) (y : ℚ) : ℚ :=
  PowerSeries.coeff n
    (∏ j ∈ Finset.Icc 1 n, (invOneSubCXPow (if (j : ℝ) ≤ m then 1 else y) j) ^ j)

/-- Definitional expansion of `eqXgfRHS`. -/
theorem eqXgfRHS_def (n : ℕ) (m : ℝ) (y : ℚ) :
    eqXgfRHS n m y =
      PowerSeries.coeff n
        (∏ j ∈ Finset.Icc 1 n, (invOneSubCXPow (if (j : ℝ) ≤ m then 1 else y) j) ^ j) := by rfl

/-- Refutation of the claimed generating function for $X_{m,n}$: at $n = 2, m = 1, y = 0$, the
left-hand side is at least $2$ while the right-hand side is $1$. -/
theorem refute_eq_xgf :
    ¬ ∀ (n : ℕ) (m : ℝ) (y : ℚ), 1 ≤ n → 0 ≤ m → m < (n : ℝ) → 0 ≤ y → y < 1 →
      eqXgfLHS n m y = eqXgfRHS n m y := by
  classical
  intro h
  have heq := h 2 1 0 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let π₁ : PlanePartitionOf 2 := ⟨twoByOneRow 1, by rw [volume_twoByOneRow]⟩
  let π₂ : PlanePartitionOf 2 := ⟨twoByOneCol 1, by rw [volume_twoByOneCol]⟩
  have hne : π₁ ≠ π₂ := by
    intro heq'
    have hval := congrArg (fun p : PlanePartitionOf 2 ↦ p.1 0 1) heq'
    simp [π₁, π₂, twoByOneRow_apply, twoByOneCol_apply] at hval
  have hx₁ : largeConjugateTraceParts 1 π₁.1 = 0 :=
    (largeConjugateTraceParts_eq_zero_iff_largestPart_le (by norm_num) π₁.1).mpr
      (by simp [π₁, largestPart_def, twoByOneRow_apply])
  have hx₂ : largeConjugateTraceParts 1 π₂.1 = 0 :=
    (largeConjugateTraceParts_eq_zero_iff_largestPart_le (by norm_num) π₂.1).mpr
      (by simp [π₂, largestPart_def, twoByOneCol_apply])
  have hlhs_ge : (2 : ℚ) ≤ eqXgfLHS 2 1 0 := by
    rw [eqXgfLHS_def]
    set S := (Set.toFinite (Set.univ : Set (PlanePartitionOf 2))).toFinset
    have hsub : ({π₁, π₂} : Finset (PlanePartitionOf 2)) ⊆ S := by
      intro x _; rw [Set.Finite.mem_toFinset]; trivial
    have hnn : ∀ π ∈ S, π ∉ ({π₁, π₂} : Finset (PlanePartitionOf 2)) →
        (0 : ℚ) ≤ (0 : ℚ) ^ largeConjugateTraceParts 1 π.1 := fun _ _ _ ↦ pow_nonneg le_rfl _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    rw [Finset.sum_pair hne, hx₁, hx₂] at hle
    norm_num at hle; exact hle
  have hrhs : eqXgfRHS 2 1 0 = 1 := by
    rw [eqXgfRHS_def]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    have h1 : ((1 : ℕ) : ℝ) ≤ (1 : ℝ) := by norm_num
    have h2 : ¬ ((2 : ℕ) : ℝ) ≤ (1 : ℝ) := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      invOneSubCXPow_zero (by omega), one_pow, mul_one, pow_one, coeff_invOneSubCXPow]
    norm_num
  linarith

/-! ### Non-vacuity witnesses on $\Omega(n)$ -/

/-- Every plane-partition space $\Omega(n)$ is nonempty. -/
theorem planePartitionCount_pos (n : ℕ) : 0 < planePartitionCount n := by
  rw [planePartitionCount_def]
  have : Nonempty (PlanePartitionOf n) := ⟨⟨singleEntry n, volume_singleEntry n⟩⟩
  exact Nat.card_pos

/-- Concrete count $q(2) = 3$ witnessing non-vacuity of $\Omega(2)$. -/
theorem planePartitionCount_two : planePartitionCount 2 = 3 := by
  rw [planePartitionCount_def]
  exact PlanePartition.natCard_volume_two

/-- Concrete count $q(3) = 6$ witnessing non-vacuity of $\Omega(3)$. -/
theorem planePartitionCount_three : planePartitionCount 3 = 6 := by
  rw [planePartitionCount_def]
  exact PlanePartition.natCard_volume_three

end

end Papers.arxiv_2003_11577
