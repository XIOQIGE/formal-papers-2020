module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco De Angelis, Marco Behrendt, Liam
   Comerford, Yuanjin Zhang, Michael Beer, "Interval propagation through the discrete Fourier
   transform", arXiv:2012.09778 (v1), https://arxiv.org/abs/2012.09778. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09778.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment

/-!
# Brute-Force Endpoints and Selective Convex-Hull Pruning Invariance

Exact characterization of the discrete Fourier transform (DFT) image of an interval-valued signal
via brute-force corner propagation and iterative convex-hull pruning.

## Main declarations

- `Papers.arxiv_2012_09778.bruteForceEndpoints_nonempty`: nonemptiness of the brute-force
  endpoint set.
- `Papers.arxiv_2012_09778.bruteForceEndpoints_card_le`: cardinality upper bound
  $|\mathrm{BruteForce}(X, k)| \le 2^N$.
- `Papers.arxiv_2012_09778.cornerSignal_dftCoeff_mem_bruteForce`: every corner signal maps into
  `bruteForceEndpoints X k`.
- `Papers.arxiv_2012_09778.bruteForceEndpoints_subset_image`: every point in
  `bruteForceEndpoints X k` is realized by a corner signal in `X`.
- `Papers.arxiv_2012_09778.segment_eq_convexHull_endpoints`: identification of a scaled real
  interval segment with the convex hull of its two complex endpoints.
- `Papers.arxiv_2012_09778.convexHull_bruteForceStep`: Minkowski-sum decomposition of the
  convex hull after one brute-force propagation step.
- `Papers.arxiv_2012_09778.dftCoeff_image_eq_convexHull_bruteForce`: exact equality between the
  $k$-th DFT image of `X` and the convex hull of `bruteForceEndpoints X k`.
- `Papers.arxiv_2012_09778.selectiveTrace_subset_bruteForce`: containment of any selective trace
  inside the brute-force endpoint set.
- `Papers.arxiv_2012_09778.selectiveTrace_nonempty`: nonemptiness of every stage of a selective
  trace.
- `Papers.arxiv_2012_09778.selectiveTrace_convexHull_eq`: inductive invariance of the convex
  hull under endpoint pruning (`IsSelectiveTrace`).
- `Papers.arxiv_2012_09778.dftCoeff_image_eq_convexHull_selective`: exact equality between the
  $k$-th DFT image of `X` and the convex hull of the terminal selective endpoint set.
- `Papers.arxiv_2012_09778.exists_selectiveTrace`: constructive existence of a selective trace
  pruning redundant interior points at every step.
- `Papers.arxiv_2012_09778.convexHull_bruteForce_subset_boundingBox`: inscription of the exact
  DFT convex hull inside the rectangular bounding box `boundingBox X k`.

## Source correspondence

Formalizes Sections 4–6 of `main.tex`:
- Section 4: exponential cardinality bound $2^N$ on propagated corner
  sums and exact zonotope representation of the DFT image as the convex hull of all corner
  evaluations.
- Section 5: invariance of the convex hull when retaining only
  convex-hull vertices at each iteration of the DFT sum.
- Section 6: inscription of the brute-force and selective convex hulls
  within the componentwise rectangular bounding box.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_09778

open NumericalAnalysis
open scoped Pointwise

/-! ### Brute-force endpoint cardinality and corner-signal realization -/

/-- One step of brute-force endpoint propagation preserves nonemptiness. -/
theorem bruteForceStep_nonempty {S : Finset ℂ} (hS : S.Nonempty) (I : RealInterval) (ω : ℂ) :
    (bruteForceStep S I ω).Nonempty := by
  obtain ⟨z, hz⟩ := hS
  exact ⟨z + (I.lo : ℂ) * ω, mem_bruteForceStep.mpr ⟨z, hz, Or.inl rfl⟩⟩

/-- Every prefix of the brute-force endpoint propagation is nonempty. -/
theorem bruteForceEndpointsPrefix_nonempty {N : ℕ} (X : IntervalSignal N) (k m : ℕ) (hm : m ≤ N) :
    (bruteForceEndpointsPrefix X k m hm).Nonempty := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [bruteForceEndpointsPrefix_succ]
    exact bruteForceStep_nonempty (ih (Nat.le_of_succ_le hm)) _ _

/-- The full brute-force endpoint set is nonempty. -/
theorem bruteForceEndpoints_nonempty {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (bruteForceEndpoints X k).Nonempty :=
  bruteForceEndpointsPrefix_nonempty X k N le_rfl

/-- One brute-force propagation step at most doubles the number of endpoints. -/
theorem bruteForceStep_card_le (S : Finset ℂ) (I : RealInterval) (ω : ℂ) :
    (bruteForceStep S I ω).card ≤ 2 * S.card := by
  obtain ⟨_, hdef⟩ := bruteForceStep_def S I ω
  rw [hdef]
  calc
    (S.image (fun z ↦ z + (I.lo : ℂ) * ω) ∪ S.image (fun z ↦ z + (I.hi : ℂ) * ω)).card
      ≤ (S.image (fun z ↦ z + (I.lo : ℂ) * ω)).card +
          (S.image (fun z ↦ z + (I.hi : ℂ) * ω)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * S.card := (two_mul S.card).symm

/-- After `m` steps, brute-force propagation produces at most $2^m$ endpoints. -/
theorem bruteForceEndpointsPrefix_card_le {N : ℕ} (X : IntervalSignal N) (k m : ℕ) (hm : m ≤ N) :
    (bruteForceEndpointsPrefix X k m hm).card ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [bruteForceEndpointsPrefix_succ]
    calc
      (bruteForceStep (bruteForceEndpointsPrefix X k m (Nat.le_of_succ_le hm))
        (X ⟨m, hm⟩) (dftWeight N k m)).card
        ≤ 2 * (bruteForceEndpointsPrefix X k m (Nat.le_of_succ_le hm)).card :=
          bruteForceStep_card_le _ _ _
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (ih (Nat.le_of_succ_le hm))
      _ = 2 ^ (m + 1) := by ring

/-- The full brute-force endpoint set has cardinality at most $2^N$. -/
theorem bruteForceEndpoints_card_le {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (bruteForceEndpoints X k).card ≤ 2 ^ N :=
  bruteForceEndpointsPrefix_card_le X k N le_rfl

/-- Partial DFT sum accumulated over the first `m` samples of a real signal `x`. -/
private noncomputable def dftPrefixSum {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    ∀ m : ℕ, m ≤ N → ℂ
  | 0, _ => 0
  | m + 1, hm =>
    dftPrefixSum x k m (Nat.le_of_succ_le hm) + (x ⟨m, hm⟩ : ℂ) * dftWeight N k m

@[simp]
private lemma dftPrefixSum_zero {N : ℕ} (x : Fin N → ℝ) (k : ℕ) (h0 : 0 ≤ N) :
    dftPrefixSum x k 0 h0 = 0 :=
  rfl

@[simp]
private lemma dftPrefixSum_succ {N : ℕ} (x : Fin N → ℝ) (k m : ℕ) (hm : m + 1 ≤ N) :
    dftPrefixSum x k (m + 1) hm =
      dftPrefixSum x k m (Nat.le_of_succ_le hm) + (x ⟨m, hm⟩ : ℂ) * dftWeight N k m :=
  rfl

private lemma dftPrefixSum_eq_sum_fin {N : ℕ} (x : Fin N → ℝ) (k m : ℕ) (hm : m ≤ N) :
    dftPrefixSum x k m hm =
      ∑ i : Fin m, (x ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℂ) * dftWeight N k i.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dftPrefixSum_succ, ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
    rfl

private lemma dftPrefixSum_full {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    dftPrefixSum x k N le_rfl = dftCoeff x k := by
  rw [dftPrefixSum_eq_sum_fin, dftCoeff_def]

private lemma dftPrefixSum_congr {N : ℕ} {x y : Fin N → ℝ} (k m : ℕ) (hm : m ≤ N)
    (hxy : ∀ j : ℕ, (hj : j < m) → x ⟨j, lt_of_lt_of_le hj hm⟩ = y ⟨j, lt_of_lt_of_le hj hm⟩) :
    dftPrefixSum x k m hm = dftPrefixSum y k m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dftPrefixSum_succ, dftPrefixSum_succ]
    congr 1
    · exact ih (Nat.le_of_succ_le hm) (fun j hj ↦ hxy j (Nat.lt_succ_of_lt hj))
    · have hlast := hxy m (Nat.lt_succ_self m)
      simp [hlast]

private lemma cornerSignal_dftPrefixSum_mem {N : ℕ} (X : IntervalSignal N) (k m : ℕ) (hm : m ≤ N)
    {x : Fin N → ℝ} (hx : ∀ n : Fin N, x n = (X n).lo ∨ x n = (X n).hi) :
    dftPrefixSum x k m hm ∈ bruteForceEndpointsPrefix X k m hm := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dftPrefixSum_succ, bruteForceEndpointsPrefix_succ, mem_bruteForceStep]
    refine ⟨dftPrefixSum x k m (Nat.le_of_succ_le hm), ih (Nat.le_of_succ_le hm), ?_⟩
    rcases hx ⟨m, hm⟩ with hlo | hhi
    · exact Or.inl (by simp [hlo])
    · exact Or.inr (by simp [hhi])

/-- Every corner signal `x` (choosing either endpoint of `X n` at every sample `n`) maps to an
element of `bruteForceEndpoints X k`. -/
theorem cornerSignal_dftCoeff_mem_bruteForce {N : ℕ} (X : IntervalSignal N) (k : ℕ)
    {x : Fin N → ℝ} (hx : ∀ n : Fin N, x n = (X n).lo ∨ x n = (X n).hi) :
    dftCoeff x k ∈ bruteForceEndpoints X k := by
  rw [← dftPrefixSum_full]
  exact cornerSignal_dftPrefixSum_mem X k N le_rfl hx

private lemma bruteForceEndpointsPrefix_subset_image {N : ℕ} (X : IntervalSignal N) (k m : ℕ)
    (hm : m ≤ N) {z : ℂ} (hz : z ∈ bruteForceEndpointsPrefix X k m hm) :
    ∃ x : Fin N → ℝ,
      (∀ n : Fin N, x n = (X n).lo ∨ x n = (X n).hi) ∧
      dftPrefixSum x k m hm = z := by
  induction m generalizing z with
  | zero =>
    rw [bruteForceEndpointsPrefix_zero, Finset.mem_singleton] at hz
    refine ⟨lowerSignal X, fun _ ↦ Or.inl rfl, ?_⟩
    simp [hz]
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    rw [bruteForceEndpointsPrefix_succ, mem_bruteForceStep] at hz
    obtain ⟨w, hw, hstep⟩ := hz
    obtain ⟨x₀, hx₀, rfl⟩ := ih hm' hw
    rcases hstep with rfl | rfl
    · refine ⟨Function.update x₀ ⟨m, hm⟩ (X ⟨m, hm⟩).lo, ?_, ?_⟩
      · intro n
        by_cases hn : n = ⟨m, hm⟩
        · subst hn
          simp
        · simp [hn, hx₀ n]
      · rw [dftPrefixSum_succ]
        have hpref :
            dftPrefixSum (Function.update x₀ ⟨m, hm⟩ (X ⟨m, hm⟩).lo) k m hm' =
              dftPrefixSum x₀ k m hm' := by
          refine dftPrefixSum_congr k m hm' (fun j hj ↦ ?_)
          have hne : (⟨j, lt_of_lt_of_le hj hm'⟩ : Fin N) ≠ ⟨m, hm⟩ := by
            intro h
            exact Nat.ne_of_lt hj (congrArg Fin.val h)
          simp [hne]
        rw [hpref, Function.update_self]
    · refine ⟨Function.update x₀ ⟨m, hm⟩ (X ⟨m, hm⟩).hi, ?_, ?_⟩
      · intro n
        by_cases hn : n = ⟨m, hm⟩
        · subst hn
          simp
        · simp [hn, hx₀ n]
      · rw [dftPrefixSum_succ]
        have hpref :
            dftPrefixSum (Function.update x₀ ⟨m, hm⟩ (X ⟨m, hm⟩).hi) k m hm' =
              dftPrefixSum x₀ k m hm' := by
          refine dftPrefixSum_congr k m hm' (fun j hj ↦ ?_)
          have hne : (⟨j, lt_of_lt_of_le hj hm'⟩ : Fin N) ≠ ⟨m, hm⟩ := by
            intro h
            exact Nat.ne_of_lt hj (congrArg Fin.val h)
          simp [hne]
        rw [hpref, Function.update_self]

/-- Every point in `bruteForceEndpoints X k` is the $k$-th DFT coefficient of a corner signal
belonging to `X`. -/
theorem bruteForceEndpoints_subset_image {N : ℕ} (X : IntervalSignal N) (k : ℕ)
    {z : ℂ} (hz : z ∈ bruteForceEndpoints X k) :
    ∃ x : Fin N → ℝ,
      (∀ n : Fin N, x n = (X n).lo ∨ x n = (X n).hi) ∧
      InIntervalSignal X x ∧
      dftCoeff x k = z := by
  obtain ⟨x, hcorner, hsum⟩ := bruteForceEndpointsPrefix_subset_image X k N le_rfl hz
  refine ⟨x, hcorner, fun n ↦ ?_, ?_⟩
  · rcases hcorner n with hlo | hhi
    · rw [hlo]
      exact (X n).mem_lo
    · rw [hhi]
      exact (X n).mem_hi
  · rw [← dftPrefixSum_full]
    exact hsum

/-! ### Zonotope image theorem: exact DFT image equals convex hull of endpoints -/

/-- The image of a closed real interval `I` under `t ↦ (t : ℂ) * ω` equals the real convex hull
of its two complex endpoints `(I.lo : ℂ) * ω` and `(I.hi : ℂ) * ω`. -/
theorem segment_eq_convexHull_endpoints (I : RealInterval) (ω : ℂ) :
    { (t : ℂ) * ω | t ∈ Set.Icc I.lo I.hi } =
      convexHull ℝ ({(I.lo : ℂ) * ω, (I.hi : ℂ) * ω} : Set ℂ) := by
  rw [convexHull_pair, segment_eq_image]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_one]
  constructor
  · rintro ⟨t, ⟨hlo, hhi⟩, rfl⟩
    rcases eq_or_lt_of_le I.le with heq | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have ht : t = I.lo := le_antisymm (heq ▸ hhi) hlo
      simp [ht]
    · have hdiff : 0 < I.hi - I.lo := sub_pos.mpr hlt
      refine ⟨(t - I.lo) / (I.hi - I.lo), ⟨div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hdiff),
        (div_le_one hdiff).mpr (sub_le_sub_right hhi I.lo)⟩, ?_⟩
      have hne : ((I.hi : ℂ) - (I.lo : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact ne_of_gt hdiff
      push_cast
      field_simp [hne]
      ring
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨(1 - θ) * I.lo + θ * I.hi, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [I.le]
    · nlinarith [I.le]
    · push_cast
      ring

/-- The convex hull of `bruteForceStep S I ω` decomposes as the Minkowski sum of
`convexHull ℝ S` and the segment between `(I.lo : ℂ) * ω` and `(I.hi : ℂ) * ω`. -/
theorem convexHull_bruteForceStep (S : Finset ℂ) (I : RealInterval) (ω : ℂ) :
    convexHull ℝ (bruteForceStep S I ω : Set ℂ) =
      convexHull ℝ (S : Set ℂ) + convexHull ℝ ({(I.lo : ℂ) * ω, (I.hi : ℂ) * ω} : Set ℂ) := by
  have hset :
      (bruteForceStep S I ω : Set ℂ) =
        (S : Set ℂ) + ({(I.lo : ℂ) * ω, (I.hi : ℂ) * ω} : Set ℂ) := by
    ext w
    simp only [Finset.mem_coe, mem_bruteForceStep, Set.mem_add, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl | rfl⟩
      · exact ⟨z, hz, (I.lo : ℂ) * ω, Or.inl rfl, rfl⟩
      · exact ⟨z, hz, (I.hi : ℂ) * ω, Or.inr rfl, rfl⟩
    · rintro ⟨z, hz, u, rfl | rfl, rfl⟩
      · exact ⟨z, hz, Or.inl rfl⟩
      · exact ⟨z, hz, Or.inr rfl⟩
  rw [hset, convexHull_add]

private lemma dftPrefixSum_image_eq_convexHull {N : ℕ} (X : IntervalSignal N) (k m : ℕ)
    (hm : m ≤ N) :
    { z : ℂ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ dftPrefixSum x k m hm = z } =
      convexHull ℝ (bruteForceEndpointsPrefix X k m hm : Set ℂ) := by
  induction m with
  | zero =>
    rw [bruteForceEndpointsPrefix_zero, Finset.coe_singleton, convexHull_singleton]
    ext z
    simp only [Set.mem_ofPred_eq, dftPrefixSum_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨lowerSignal X, lowerSignal_mem X, h.symm⟩⟩
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    have hsplit :
        { z : ℂ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ dftPrefixSum x k (m + 1) hm = z } =
          { z : ℂ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ dftPrefixSum x k m hm' = z } +
            { (t : ℂ) * dftWeight N k m | t ∈ Set.Icc (X ⟨m, hm⟩).lo (X ⟨m, hm⟩).hi } := by
      ext z
      simp only [Set.mem_ofPred_eq, dftPrefixSum_succ, Set.mem_add, Set.mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨dftPrefixSum x k m hm', ⟨x, hx, rfl⟩, (x ⟨m, hm⟩ : ℂ) * dftWeight N k m,
          ⟨x ⟨m, hm⟩, hx ⟨m, hm⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨Function.update x₀ ⟨m, hm⟩ t, ?_, ?_⟩
        · intro n
          by_cases hn : n = ⟨m, hm⟩
          · subst hn
            simp only [Function.update_self]
            exact ht
          · simp [hn, hx₀ n]
        · have hpref :
              dftPrefixSum (Function.update x₀ ⟨m, hm⟩ t) k m hm' =
                dftPrefixSum x₀ k m hm' := by
            refine dftPrefixSum_congr k m hm' (fun j hj ↦ ?_)
            have hne : (⟨j, lt_of_lt_of_le hj hm'⟩ : Fin N) ≠ ⟨m, hm⟩ := by
              intro h
              exact Nat.ne_of_lt hj (congrArg Fin.val h)
            simp [hne]
          rw [hpref, Function.update_self]
    rw [hsplit, ih hm', segment_eq_convexHull_endpoints, bruteForceEndpointsPrefix_succ,
      convexHull_bruteForceStep]

/-- **Zonotope Image Theorem**: the exact set of $k$-th DFT coefficients attained by signals
`x` in `X` equals the real convex hull of the brute-force endpoint set `bruteForceEndpoints X k`.
-/
theorem dftCoeff_image_eq_convexHull_bruteForce {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    { z : ℂ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ dftCoeff x k = z } =
      convexHull ℝ (bruteForceEndpoints X k : Set ℂ) := by
  have hfull := dftPrefixSum_image_eq_convexHull X k N le_rfl
  simpa only [dftPrefixSum_full, bruteForceEndpoints_def] using hfull

/-! ### Selective convex-hull pruning invariance -/

private lemma bruteForceStep_mono {S₁ S₂ : Finset ℂ} (hS : S₁ ⊆ S₂) (I : RealInterval) (ω : ℂ) :
    bruteForceStep S₁ I ω ⊆ bruteForceStep S₂ I ω := by
  intro w hw
  obtain ⟨z, hz, hstep⟩ := mem_bruteForceStep.mp hw
  exact mem_bruteForceStep.mpr ⟨z, hS hz, hstep⟩

/-- Every prefix stage `m ≤ N` of a selective trace is a subset of the corresponding brute-force
endpoint set. -/
theorem selectiveTrace_subset_bruteForcePrefix {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) (m : ℕ) (hm : m ≤ N) :
    H ⟨m, Nat.lt_succ_of_le hm⟩ ⊆ bruteForceEndpointsPrefix X k m hm := by
  induction m with
  | zero =>
    have h0 : H ⟨0, Nat.lt_succ_of_le hm⟩ = H 0 := rfl
    rw [h0, hH.1, bruteForceEndpointsPrefix_zero]
  | succ m ih =>
    have hlt : m < N := Nat.lt_of_succ_le hm
    obtain ⟨hsub, _⟩ := hH.2 m hlt
    rw [bruteForceEndpointsPrefix_succ]
    exact Finset.Subset.trans hsub (bruteForceStep_mono (ih (Nat.le_of_succ_le hm)) _ _)

/-- The terminal selective endpoint set is a subset of `bruteForceEndpoints X k`. -/
theorem selectiveTrace_subset_bruteForce {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    H (Fin.last N) ⊆ bruteForceEndpoints X k :=
  selectiveTrace_subset_bruteForcePrefix hH N le_rfl

/-- The terminal selective endpoint set has cardinality at most $2^N$. -/
theorem selectiveTrace_card_le {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    (H (Fin.last N)).card ≤ 2 ^ N :=
  le_trans (Finset.card_le_card (selectiveTrace_subset_bruteForce hH))
    (bruteForceEndpoints_card_le X k)

/-- **Selective Pruning Invariance**: at every step `m ≤ N`, a selective trace `H` has the exact
same real convex hull as the full brute-force endpoint set `bruteForceEndpointsPrefix X k m hm`.
-/
theorem selectiveTrace_convexHull_eq {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) (m : ℕ) (hm : m ≤ N) :
    convexHull ℝ (H ⟨m, Nat.lt_succ_of_le hm⟩ : Set ℂ) =
      convexHull ℝ (bruteForceEndpointsPrefix X k m hm : Set ℂ) := by
  induction m with
  | zero =>
    have h0 : H ⟨0, Nat.lt_succ_of_le hm⟩ = H 0 := rfl
    rw [h0, hH.1, bruteForceEndpointsPrefix_zero]
  | succ m ih =>
    have hlt : m < N := Nat.lt_of_succ_le hm
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    obtain ⟨_, hhull⟩ := hH.2 m hlt
    rw [hhull, convexHull_bruteForceStep, ih hm', bruteForceEndpointsPrefix_succ,
      convexHull_bruteForceStep]

/-- Every stage `i : Fin (N + 1)` of a selective trace is nonempty. -/
theorem selectiveTrace_nonempty {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) (i : Fin (N + 1)) :
    (H i).Nonempty := by
  have hi : i.1 ≤ N := Nat.le_of_lt_succ i.2
  obtain ⟨z, hz⟩ := bruteForceEndpointsPrefix_nonempty X k i.1 hi
  have hzHull : z ∈ convexHull ℝ (H i : Set ℂ) := by
    rw [selectiveTrace_convexHull_eq hH i.1 hi]
    exact subset_convexHull ℝ _ hz
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  simp [hempty] at hzHull

/-- **Exact Selective DFT Image Theorem**: for any valid selective trace `H`, the exact $k$-th
DFT image of `X` equals the real convex hull of the terminal selective endpoint set
`H (Fin.last N)`. -/
theorem dftCoeff_image_eq_convexHull_selective {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    { z : ℂ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ dftCoeff x k = z } =
      convexHull ℝ (H (Fin.last N) : Set ℂ) := by
  have hlast : H (Fin.last N) = H ⟨N, Nat.lt_succ_of_le le_rfl⟩ := rfl
  rw [dftCoeff_image_eq_convexHull_bruteForce, bruteForceEndpoints_def, hlast,
    selectiveTrace_convexHull_eq hH N le_rfl]

private noncomputable def pruneHullAux : ℕ → Finset ℂ → Finset ℂ
  | 0, S => S
  | n + 1, S => by
    classical
    exact if h : ∃ z ∈ S, z ∈ convexHull ℝ ((S.erase z : Finset ℂ) : Set ℂ) then
      pruneHullAux n (S.erase h.choose)
    else
      S

private lemma pruneHullAux_subset (n : ℕ) (S : Finset ℂ) : pruneHullAux n S ⊆ S := by
  classical
  induction n generalizing S with
  | zero => exact Finset.Subset.refl S
  | succ n ih =>
    rw [pruneHullAux]
    split_ifs with h
    · exact Finset.Subset.trans (ih (S.erase h.choose)) (Finset.erase_subset _ _)
    · exact Finset.Subset.refl S

private lemma convexHull_pruneHullAux (n : ℕ) (S : Finset ℂ) :
    convexHull ℝ (pruneHullAux n S : Set ℂ) = convexHull ℝ (S : Set ℂ) := by
  classical
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [pruneHullAux]
    split_ifs with h
    · rw [ih (S.erase h.choose)]
      apply le_antisymm
      · exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      · refine (convex_convexHull ℝ
          ((S.erase h.choose : Finset ℂ) : Set ℂ)).convexHull_subset_iff.mpr ?_
        intro x hx
        rw [Finset.mem_coe] at hx
        by_cases hxeq : x = h.choose
        · rw [hxeq]
          exact h.choose_spec.2
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxeq, hx⟩))
    · rfl

private noncomputable def pruneHullStep (S : Finset ℂ) : Finset ℂ :=
  pruneHullAux S.card S

private noncomputable def canonicalSelectivePrefix {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ m : ℕ, m ≤ N → Finset ℂ
  | 0, _ => {0}
  | m + 1, hm =>
    pruneHullStep (bruteForceStep (canonicalSelectivePrefix X k m (Nat.le_of_succ_le hm))
      (X ⟨m, hm⟩) (dftWeight N k m))

/-- Constructive existence of a valid selective convex-hull pruning trace `H` for every
interval signal `X` and frequency index `k`. -/
theorem exists_selectiveTrace {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ H : Fin (N + 1) → Finset ℂ, IsSelectiveTrace X k H := by
  refine ⟨fun i ↦ canonicalSelectivePrefix X k i.1 (Nat.le_of_lt_succ i.2), rfl, fun m hm ↦ ?_⟩
  exact ⟨pruneHullAux_subset _ _, convexHull_pruneHullAux _ _⟩

/-! ### Inscription of the exact convex hull inside the rectangular bounding box -/

private lemma convex_complexRectInterval_mem (Z : ComplexRectInterval) :
    Convex ℝ { z : ℂ | Z.mem z } := by
  intro z hz w hw a b ha hb hab
  simp only [Set.mem_ofPred_eq, ComplexRectInterval.mem_def, RealInterval.mem_def] at hz hw ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc
      Z.re.lo = (a + b) * Z.re.lo := by rw [hab, one_mul]
      _ = a * Z.re.lo + b * Z.re.lo := add_mul a b Z.re.lo
      _ ≤ a * z.re + b * w.re :=
        add_le_add (mul_le_mul_of_nonneg_left hz.1.1 ha) (mul_le_mul_of_nonneg_left hw.1.1 hb)
  · calc
      a * z.re + b * w.re ≤ a * Z.re.hi + b * Z.re.hi :=
        add_le_add (mul_le_mul_of_nonneg_left hz.1.2 ha) (mul_le_mul_of_nonneg_left hw.1.2 hb)
      _ = (a + b) * Z.re.hi := (add_mul a b Z.re.hi).symm
      _ = Z.re.hi := by rw [hab, one_mul]
  · calc
      Z.im.lo = (a + b) * Z.im.lo := by rw [hab, one_mul]
      _ = a * Z.im.lo + b * Z.im.lo := add_mul a b Z.im.lo
      _ ≤ a * z.im + b * w.im :=
        add_le_add (mul_le_mul_of_nonneg_left hz.2.1 ha) (mul_le_mul_of_nonneg_left hw.2.1 hb)
  · calc
      a * z.im + b * w.im ≤ a * Z.im.hi + b * Z.im.hi :=
        add_le_add (mul_le_mul_of_nonneg_left hz.2.2 ha) (mul_le_mul_of_nonneg_left hw.2.2 hb)
      _ = (a + b) * Z.im.hi := (add_mul a b Z.im.hi).symm
      _ = Z.im.hi := by rw [hab, one_mul]

private lemma dftPrefixSum_mem_boundingBoxPrefix {N : ℕ} (X : IntervalSignal N) (k m : ℕ)
    (hm : m ≤ N) {x : Fin N → ℝ} (hx : InIntervalSignal X x) :
    (boundingBoxPrefix X k m hm).mem (dftPrefixSum x k m hm) := by
  induction m with
  | zero =>
    rw [boundingBoxPrefix_zero, dftPrefixSum_zero, ComplexRectInterval.mem_singleton]
  | succ m ih =>
    rw [boundingBoxPrefix_succ, dftPrefixSum_succ]
    refine ComplexRectInterval.mem_add (ih (Nat.le_of_succ_le hm)) ?_
    rw [ComplexRectInterval.mem_def, termBox_re, termBox_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    exact ⟨by rw [mul_comm]; exact RealInterval.mem_smul (hx ⟨m, hm⟩),
      by rw [mul_comm]; exact RealInterval.mem_smul (hx ⟨m, hm⟩)⟩

/-- Every brute-force endpoint lies inside the componentwise rectangular bounding box
`boundingBox X k`. -/
theorem bruteForceEndpoints_subset_boundingBox {N : ℕ} (X : IntervalSignal N) (k : ℕ)
    {z : ℂ} (hz : z ∈ bruteForceEndpoints X k) :
    (boundingBox X k).mem z := by
  obtain ⟨x, _, hx, rfl⟩ := bruteForceEndpoints_subset_image X k hz
  rw [boundingBox_def, ← dftPrefixSum_full]
  exact dftPrefixSum_mem_boundingBoxPrefix X k N le_rfl hx

/-- The real convex hull of `bruteForceEndpoints X k` is inscribed inside the rectangular
bounding box `boundingBox X k`. -/
theorem convexHull_bruteForce_subset_boundingBox {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    convexHull ℝ (bruteForceEndpoints X k : Set ℂ) ⊆ { z : ℂ | (boundingBox X k).mem z } := by
  refine (convex_complexRectInterval_mem (boundingBox X k)).convexHull_subset_iff.mpr ?_
  intro z hz
  exact bruteForceEndpoints_subset_boundingBox X k hz

/-- The real convex hull of the terminal selective endpoint set `H (Fin.last N)` is inscribed
inside `boundingBox X k`. -/
theorem convexHull_selective_subset_boundingBox {N : ℕ} {X : IntervalSignal N} {k : ℕ}
    {H : Fin (N + 1) → Finset ℂ} (hH : IsSelectiveTrace X k H) :
    convexHull ℝ (H (Fin.last N) : Set ℂ) ⊆ { z : ℂ | (boundingBox X k).mem z } := by
  have hlast : H (Fin.last N) = H ⟨N, Nat.lt_succ_of_le le_rfl⟩ := rfl
  rw [hlast, selectiveTrace_convexHull_eq hH N le_rfl]
  exact convexHull_bruteForce_subset_boundingBox X k

end Papers.arxiv_2012_09778
