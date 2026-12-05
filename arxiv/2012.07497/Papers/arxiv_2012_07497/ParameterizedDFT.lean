module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulo Queiroz, João P. Vilela, Edmundo
   Monteiro, "Is FFT Fast Enough for Beyond-5G Communications?", arXiv:2012.07497 (v1),
   https://arxiv.org/abs/2012.07497v1, DOI: https://doi.org/10.1109/ACCESS.2022.3210519. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2012_07497.Circuits

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Parameterized DFT for Vector OFDM and Scalable Throughput

Complete formalization under standard Lean axioms of Subsections III-A, III-B, and III-C
of Queiroz, Vilela, and Monteiro, *Is FFT Fast Enough for Beyond 5G Communications? A
Throughput-Complexity Analysis for OFDM Signals* (`arXiv:2012.07497v1`):

1. **Vector OFDM block structure and normalization**: equivalence between flat length-$(L M)$
   symbols and $L$ vector blocks of length $M$ via `finProdFinEquiv`, `ZMod.blockSlice`, and
   `ZMod.blockJoin`, the unnormalized time-domain vector-block sum
   (`blockSlice_blockUnnormalizedIDFT_eq_sum_fin`), exact normalized inversion
   (`ZMod.blockDFT_blockIDFT`, `ZMod.inv_smul_blockDFT_blockUnnormalizedIDFT`), and sharp
   witnesses for the double-$L^{-1}$ scaling and $q = L$ endpoint periodicity.
2. **Imperative PDFT loop semantics and straight-line circuit**:
   initialization loop `pdftInitLoop`, inner step `pdftStep`, triple nested `Fin.foldl` execution
   `pdftRun` proved equal to `ZMod.blockUnnormalizedIDFT`, iteration count `M * L ^ 2`, and
   explicit straight-line circuit `pdftCircuit` with `mulCount = M * L ^ 2`,
   `addCount = M * L ^ 2`, `subCount = 0`, and `size = 2 * M * L ^ 2`.
3. **Scalable throughput under $L = \Theta(1)$**: fixed-$L$ and general
   $\Theta(1)$-parameterized non-nullifying spectro-computational throughput
   (`tendsto_vofdm_scThroughput_atTop`, `isSCScalable_pdftMulComplexity`,
   `nonNullifyingSC_pdftMulComplexity`, `nonNullifyingSC_of_isTheta_const`,
   `nonNullifyingSC_of_eventually_bdd_parameter`).

## Main declarations

* `Papers.arxiv_2012_07497.blockSlice_natCast_eq_finProdFinEquiv`,
  `Papers.arxiv_2012_07497.blockSlice_blockUnnormalizedIDFT_eq_sum_fin`,
  `Papers.arxiv_2012_07497.inv_smul_blockDFT_blockIDFT_ne_self`,
  `Papers.arxiv_2012_07497.exists_nonzero_double_inv_smul_ne_self`,
  `Papers.arxiv_2012_07497.vofdm_periodic_block_at_L`
* `Papers.arxiv_2012_07497.pdftInit`, `Papers.arxiv_2012_07497.pdftStep`,
  `Papers.arxiv_2012_07497.pdftRun`, `Papers.arxiv_2012_07497.pdftRun_eq_blockUnnormalizedIDFT`,
  `Papers.arxiv_2012_07497.pdftCircuit`, `Papers.arxiv_2012_07497.pdftCircuit_eval`,
  `Papers.arxiv_2012_07497.pdftCircuit_mulCount`, `Papers.arxiv_2012_07497.pdftCircuit_addCount`
* `Papers.arxiv_2012_07497.pdftMulComplexity`,
  `Papers.arxiv_2012_07497.tendsto_vofdm_scThroughput_atTop`,
  `Papers.arxiv_2012_07497.isSCScalable_pdftMulComplexity`,
  `Papers.arxiv_2012_07497.nonNullifyingSC_pdftMulComplexity`,
  `Papers.arxiv_2012_07497.nonNullifyingSC_of_isTheta_const`,
  `Papers.arxiv_2012_07497.nonNullifyingSC_of_eventually_bdd_parameter`

## Source correspondence

* `pdft.tex` (`arXiv:2012.07497v1`, Subsections III-A--III-C):
  - Subsections III-A & III-B (--,
    lines 687--747): `blockSlice_natCast_eq_finProdFinEquiv`,
    `blockSlice_blockUnnormalizedIDFT_eq_sum_fin`, `blockSlice_blockIDFT_eq_inv_smul_sum_fin`,
    `blockSlice_blockDFT_eq_sum_fin`, `inv_smul_blockDFT_blockIDFT_eq_inv_smul`,
    `inv_smul_blockDFT_blockIDFT_ne_self`, `exists_nonzero_double_inv_smul_ne_self`,
    `vofdm_periodic_block_at_L`.
  - Algorithm 1 (, lines 761--788): `pdftTwiddle`, `pdftInit`, `pdftInitLoop`,
    `pdftStep`, `pdftRun`, `pdftRun_eq_blockUnnormalizedIDFT`, `inv_smul_blockDFT_pdftRun`,
    `pdftLoopIterations_eq`, `pdftCircuit`, `pdftCircuit_eval`, `pdftCircuit_mulCount`,
    `pdftCircuit_addCount`, `pdftCircuit_subCount`, `pdftCircuit_inputReads`.
  - Subsection III-C, Lemma 3 (, , lines 790--839):
    `pdftMulComplexity`, `pdftCircuit_mulCount_cast_eq`, `tendsto_vofdm_ratio_atTop`,
    `tendsto_vofdm_scThroughput_atTop`, `isSCScalable_pdftMulComplexity`,
    `nonNullifyingSC_pdftMulComplexity`, `isTheta_pdftMulComplexity_of_isTheta_const`,
    `nonNullifyingSC_of_isTheta_const`, `nonNullifyingSC_of_eventually_bdd_parameter`.

## Formalization Notes

* In `pdft.tex` lines 745--746, placing the $1/L$ factor on both the inverse and forward block
  transforms scales a nonzero signal by $1/L \ne 1$ for $L \ge 2$
  (`inv_smul_blockDFT_blockIDFT_eq_inv_smul`, `inv_smul_blockDFT_blockIDFT_ne_self`), whereas
  exact inversion holds via `ZMod.blockDFT (ZMod.blockIDFT X) = X` or
  `(L : ℂ)⁻¹ • ZMod.blockDFT (ZMod.blockUnnormalizedIDFT X) = X`; in addition, writing index ranges
  $0, 1, \dots, L$ instead of $0, 1, \dots, L - 1$ lists $L + 1$ indices whose $q = L$ sum
  duplicates $q = 0$ by periodicity (`vofdm_periodic_block_at_L`).
-/

public section

namespace Papers.arxiv_2012_07497

open scoped BigOperators ZMod

section VectorOFDM

private lemma blockIndex_lt (L M : ℕ) (q : Fin L) (m : Fin M) :
    q.val * M + m.val < L * M := by
  have h := (finProdFinEquiv (q, m)).isLt
  simp only [finProdFinEquiv_apply_val] at h
  linarith

private lemma finProdFinEquiv_eq_mk (L M : ℕ) (q : Fin L) (m : Fin M) :
    finProdFinEquiv (q, m) = ⟨q.val * M + m.val, blockIndex_lt L M q m⟩ := by
  ext
  simp only [finProdFinEquiv_apply_val]
  ring

/-- Evaluation of the $l$-th vector block (`l : Fin L`) of a length-$(L M)$ signal `X` at
intra-block coordinate `m : Fin M` equals `X` at flat index `finProdFinEquiv (l, m)`
($l M + m$). -/
theorem blockSlice_natCast_eq_finProdFinEquiv {L M : ℕ} [NeZero L]
    (X : Fin (L * M) → ℂ) (l : Fin L) (m : Fin M) :
    ZMod.blockSlice X (l.val : ZMod L) m = X (finProdFinEquiv (l, m)) := by
  rw [ZMod.blockSlice_apply]
  have hfin : (⟨(l.val : ZMod L).val, (l.val : ZMod L).val_lt⟩ : Fin L) = l :=
    Fin.ext (ZMod.val_natCast_of_lt l.isLt)
  rw [hfin]

/-- Vector-block form of the unnormalized V-OFDM time-domain transform: for each `q : Fin L`, the
$q$-th time-domain vector block of `ZMod.blockUnnormalizedIDFT X` is the sum of the $L$ frequency
vector blocks weighted by $e^{2\pi i q l / L}$. -/
theorem blockSlice_blockUnnormalizedIDFT_eq_sum_fin {L M : ℕ} [NeZero L]
    (X : Fin (L * M) → ℂ) (q : Fin L) :
    ZMod.blockSlice (ZMod.blockUnnormalizedIDFT X) (q.val : ZMod L) =
      ∑ l : Fin L,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((q.val : ℂ) * (l.val : ℂ) / (L : ℂ))) •
          (fun m : Fin M ↦ X (finProdFinEquiv (l, m))) := by
  ext m
  rw [blockSlice_natCast_eq_finProdFinEquiv, Finset.sum_apply, finProdFinEquiv_eq_mk,
    ZMod.blockUnnormalizedIDFT_eq_sum_fin X q.isLt m.isLt (blockIndex_lt L M q m)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rfl

/-- Vector-block form of the normalized inverse transform `ZMod.blockIDFT`: for each `q : Fin L`,
the $q$-th vector block equals $L^{-1} \sum_{l=0}^{L-1} e^{2\pi i q l / L} \mathbf{x}_l$. -/
theorem blockSlice_blockIDFT_eq_inv_smul_sum_fin {L M : ℕ} [NeZero L]
    (X : Fin (L * M) → ℂ) (q : Fin L) :
    ZMod.blockSlice (ZMod.blockIDFT X) (q.val : ZMod L) =
      (L : ℂ)⁻¹ • ∑ l : Fin L,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((q.val : ℂ) * (l.val : ℂ) / (L : ℂ))) •
          ZMod.blockSlice X (l.val : ZMod L) := by
  ext m
  rw [blockSlice_natCast_eq_finProdFinEquiv, Pi.smul_apply, Finset.sum_apply,
    finProdFinEquiv_eq_mk, ZMod.blockIDFT_eq_sum_fin X q.isLt m.isLt (blockIndex_lt L M q m)]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Pi.smul_apply, blockSlice_natCast_eq_finProdFinEquiv]

/-- Vector-block form of the forward transform `ZMod.blockDFT`: for each `l : Fin L`, the $l$-th
vector block equals $\sum_{q=0}^{L-1} e^{-2\pi i q l / L} \mathbf{y}_q$, pairing with
`ZMod.blockIDFT` for exact round-trip inversion `ZMod.blockDFT (ZMod.blockIDFT X) = X`. -/
theorem blockSlice_blockDFT_eq_sum_fin {L M : ℕ} [NeZero L]
    (Y : Fin (L * M) → ℂ) (l : Fin L) :
    ZMod.blockSlice (ZMod.blockDFT Y) (l.val : ZMod L) =
      ∑ q : Fin L,
        Complex.exp (-2 * ↑Real.pi * Complex.I * ((q.val : ℂ) * (l.val : ℂ) / (L : ℂ))) •
          ZMod.blockSlice Y (q.val : ZMod L) := by
  ext m
  rw [blockSlice_natCast_eq_finProdFinEquiv, Finset.sum_apply, finProdFinEquiv_eq_mk,
    ZMod.blockDFT_eq_sum_fin Y l.isLt m.isLt (blockIndex_lt L M l m)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Pi.smul_apply, blockSlice_natCast_eq_finProdFinEquiv]

/-- Placing the normalization factor $L^{-1}$ on both `ZMod.blockIDFT` and `ZMod.blockDFT` scales
every input signal `X` by $L^{-1}$. -/
theorem inv_smul_blockDFT_blockIDFT_eq_inv_smul {L M : ℕ} [NeZero L]
    (X : Fin (L * M) → ℂ) :
    (L : ℂ)⁻¹ • ZMod.blockDFT (ZMod.blockIDFT X) = (L : ℂ)⁻¹ • X := by
  rw [ZMod.blockDFT_blockIDFT]

/-- For $L \ge 2$ and any nonzero signal `X : Fin (L * M) → ℂ`, applying $L^{-1}$ on both the
inverse and forward block transforms fails to recover `X`. -/
theorem inv_smul_blockDFT_blockIDFT_ne_self {L M : ℕ} [NeZero L] (hL : 2 ≤ L)
    {X : Fin (L * M) → ℂ} (hX : X ≠ 0) :
    (L : ℂ)⁻¹ • ZMod.blockDFT (ZMod.blockIDFT X) ≠ X := by
  rw [inv_smul_blockDFT_blockIDFT_eq_inv_smul]
  intro heq
  have hL1 : (L : ℂ) ≠ 1 := by
    intro h1
    have hnat : L = 1 := Nat.cast_eq_one.mp h1
    omega
  obtain ⟨k, hk⟩ : ∃ k : Fin (L * M), X k ≠ 0 := Function.ne_iff.mp hX
  have hfk := congrFun heq k
  rw [Pi.smul_apply, smul_eq_mul] at hfk
  have hinv1 : (L : ℂ)⁻¹ = 1 := mul_right_cancel₀ hk (by simpa using hfk)
  exact hL1 (inv_eq_one.mp hinv1)

/-- Concrete nonzero witness confirming that for every $L \ge 2$ and $M \ge 1$, the constant-one
signal is not fixed when $L^{-1}$ is applied on both block transforms. -/
theorem exists_nonzero_double_inv_smul_ne_self {L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L) :
    ∃ X : Fin (L * M) → ℂ, X ≠ 0 ∧ (L : ℂ)⁻¹ • ZMod.blockDFT (ZMod.blockIDFT X) ≠ X := by
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro h0
    have hpos : 0 < L * M := Nat.mul_pos (NeZero.pos L) (NeZero.pos M)
    have h10 : (1 : ℂ) = 0 := congrFun h0 ⟨0, hpos⟩
    exact one_ne_zero h10
  · exact inv_smul_blockDFT_blockIDFT_ne_self hL (by
      intro h0
      have hpos : 0 < L * M := Nat.mul_pos (NeZero.pos L) (NeZero.pos M)
      exact one_ne_zero (congrFun h0 ⟨0, hpos⟩))

/-- Evaluating the vector-block exponential sum at $q = L$ duplicates the $q = 0$ vector block by
$2\pi i$-periodicity of the complex exponential, while `Finset.Icc 0 L` has $L + 1$ elements. -/
theorem vofdm_periodic_block_at_L {L M : ℕ} [NeZero L] (X : Fin (L * M) → ℂ) :
    (Finset.Icc 0 L).card = L + 1 ∧
      (∑ l : Fin L,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((L : ℂ) * (l.val : ℂ) / (L : ℂ))) •
          ZMod.blockSlice X (l.val : ZMod L)) =
      ∑ l : Fin L,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℂ) * (l.val : ℂ) / (L : ℂ))) •
          ZMod.blockSlice X (l.val : ZMod L) := by
  refine ⟨by simp, Finset.sum_congr rfl fun l _ ↦ ?_⟩
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hexp : 2 * ↑Real.pi * Complex.I * ((L : ℂ) * (l.val : ℂ) / (L : ℂ)) =
      (l.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hL]
  rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  simp

end VectorOFDM

section ImperativePDFT

/-- Complex twiddle factor $e^{2\pi i q l / L}$ multiplying the $l$-th frequency block in the
$q$-th time-domain vector block of the PDFT algorithm. -/
noncomputable def pdftTwiddle (L : ℕ) (q l : Fin L) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * ((q.val : ℂ) * (l.val : ℂ) / (L : ℂ)))

/-- Definitional equality for `pdftTwiddle`. -/
theorem pdftTwiddle_def (L : ℕ) (q l : Fin L) :
    pdftTwiddle L q l =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((q.val : ℂ) * (l.val : ℂ) / (L : ℂ))) := by
  rfl

@[simp, grind =]
theorem pdftTwiddle_apply (L : ℕ) (q l : Fin L) :
    pdftTwiddle L q l =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((q.val : ℂ) * (l.val : ℂ) / (L : ℂ))) := by
  rfl

/-- Zero-initialized length-$(L M)$ time-domain buffer for the PDFT algorithm. -/
def pdftInit (L M : ℕ) : Fin (L * M) → ℂ := 0

/-- Definitional equality for `pdftInit`. -/
theorem pdftInit_def (L M : ℕ) : pdftInit L M = 0 := by rfl

@[simp, grind =]
theorem pdftInit_apply (L M : ℕ) (k : Fin (L * M)) : pdftInit L M k = 0 := by rfl

/-- Explicit imperative initialization loop setting `Y_i ← 0` for `i = 0, ..., L * M - 1` from an
arbitrary initial array `Y₀`. -/
def pdftInitLoop (L M : ℕ) (Y₀ : Fin (L * M) → ℂ) : Fin (L * M) → ℂ :=
  Fin.foldl (L * M) (fun Y i ↦ Function.update Y i 0) Y₀

/-- Definitional equality for `pdftInitLoop`. -/
theorem pdftInitLoop_def (L M : ℕ) (Y₀ : Fin (L * M) → ℂ) :
    pdftInitLoop L M Y₀ = Fin.foldl (L * M) (fun Y i ↦ Function.update Y i 0) Y₀ := by rfl

private lemma foldl_update_zero_aux {N : ℕ} {ι : Type*} [DecidableEq ι] (emb : Fin N → ι)
    (Y₀ : ι → ℂ) (x : ι) :
    Fin.foldl N (fun Y i ↦ Function.update Y (emb i) 0) Y₀ x =
      if ∃ i : Fin N, emb i = x then 0 else Y₀ x := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    by_cases hx : x = emb (Fin.last n)
    · subst hx
      have hex : ∃ i : Fin (n + 1), emb i = emb (Fin.last n) := ⟨Fin.last n, rfl⟩
      simp [hex]
    · rw [Function.update_of_ne hx, ih (fun i ↦ emb i.castSucc)]
      have hiff : (∃ i : Fin (n + 1), emb i = x) ↔ ∃ i : Fin n, emb i.castSucc = x := by
        rw [Fin.exists_fin_succ']
        exact ⟨fun h ↦ h.resolve_right fun hlast ↦ hx hlast.symm, fun h ↦ Or.inl h⟩
      simp [hiff]

/-- Running `pdftInitLoop` on any initial buffer `Y₀` produces the zero buffer `pdftInit L M`. -/
@[simp]
theorem pdftInitLoop_eq_pdftInit (L M : ℕ) (Y₀ : Fin (L * M) → ℂ) :
    pdftInitLoop L M Y₀ = pdftInit L M := by
  ext k
  rw [pdftInitLoop_def, foldl_update_zero_aux (fun i ↦ i) Y₀ k]
  simp [pdftInit]

/-- Single inner-loop update of the PDFT algorithm, accumulating
$X_{l M + m} e^{2\pi i q l / L}$ into $Y_{q M + m}$ via `finProdFinEquiv`. -/
noncomputable def pdftStep (L M : ℕ) (X Y : Fin (L * M) → ℂ)
    (q : Fin L) (m : Fin M) (l : Fin L) : Fin (L * M) → ℂ :=
  Function.update Y (finProdFinEquiv (q, m))
    (Y (finProdFinEquiv (q, m)) +
      X (finProdFinEquiv (l, m)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((q.val : ℂ) * (l.val : ℂ) / (L : ℂ))))

/-- Definitional equality for `pdftStep`. -/
theorem pdftStep_def (L M : ℕ) (X Y : Fin (L * M) → ℂ)
    (q : Fin L) (m : Fin M) (l : Fin L) :
    pdftStep L M X Y q m l =
      Function.update Y (finProdFinEquiv (q, m))
        (Y (finProdFinEquiv (q, m)) +
          X (finProdFinEquiv (l, m)) * pdftTwiddle L q l) := by
  rfl

/-- Triple nested imperative loop of the PDFT algorithm (`q = 0..L-1`, `m = 0..M-1`, `l = 0..L-1`)
starting from `pdftInit L M`. -/
noncomputable def pdftRun (L M : ℕ) (X : Fin (L * M) → ℂ) : Fin (L * M) → ℂ :=
  Fin.foldl L
    (fun Y q ↦
      Fin.foldl M
        (fun Y m ↦
          Fin.foldl L (fun Y l ↦ pdftStep L M X Y q m l) Y)
        Y)
    (pdftInit L M)

/-- Definitional equality for `pdftRun`. -/
theorem pdftRun_def (L M : ℕ) (X : Fin (L * M) → ℂ) :
    pdftRun L M X =
      Fin.foldl L
        (fun Y q ↦
          Fin.foldl M
            (fun Y m ↦
              Fin.foldl L (fun Y l ↦ pdftStep L M X Y q m l) Y)
            Y)
        (pdftInit L M) := by
  rfl

private lemma foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (g : Fin n → α) (acc : α) :
    Fin.foldl n (fun s i ↦ s + g i) acc = acc + ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, ih (fun i ↦ g i.castSucc), Fin.sum_univ_castSucc, add_assoc]

private lemma pdftStep_eq_add_single (L M : ℕ) (X Y : Fin (L * M) → ℂ)
    (q : Fin L) (m : Fin M) (l : Fin L) :
    pdftStep L M X Y q m l =
      Y + Pi.single (finProdFinEquiv (q, m))
        (X (finProdFinEquiv (l, m)) * pdftTwiddle L q l) := by
  ext k
  rw [pdftStep_def, Pi.add_apply]
  by_cases hk : k = finProdFinEquiv (q, m)
  · subst hk
    simp
  · rw [Function.update_of_ne hk, Pi.single_eq_of_ne hk, add_zero]

/-- Exact functional correctness of the imperative PDFT algorithm: `pdftRun L M X` computes
`ZMod.blockUnnormalizedIDFT X` for all $L \ge 1$, $M \ge 0$, and all inputs
$X \in \mathrm{Fin}(L M) \to \mathbb{C}$. -/
theorem pdftRun_eq_blockUnnormalizedIDFT (L M : ℕ) [NeZero L]
    (X : Fin (L * M) → ℂ) :
    pdftRun L M X = ZMod.blockUnnormalizedIDFT X := by
  rw [pdftRun_def]
  have hinner (q : Fin L) (m : Fin M) (Y : Fin (L * M) → ℂ) :
      Fin.foldl L (fun Y l ↦ pdftStep L M X Y q m l) Y =
        Y + ∑ l : Fin L,
          Pi.single (finProdFinEquiv (q, m))
            (X (finProdFinEquiv (l, m)) * pdftTwiddle L q l) := by
    simp_rw [pdftStep_eq_add_single]
    exact foldl_add_eq_sum L _ Y
  have hmid (q : Fin L) (Y : Fin (L * M) → ℂ) :
      Fin.foldl M (fun Y m ↦ Fin.foldl L (fun Y l ↦ pdftStep L M X Y q m l) Y) Y =
        Y + ∑ m : Fin M, ∑ l : Fin L,
          Pi.single (finProdFinEquiv (q, m))
            (X (finProdFinEquiv (l, m)) * pdftTwiddle L q l) := by
    simp_rw [hinner]
    exact foldl_add_eq_sum M _ Y
  simp_rw [hmid]
  rw [foldl_add_eq_sum L _ (pdftInit L M), pdftInit_def, zero_add]
  ext k
  obtain ⟨⟨q₀, m₀⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [Finset.sum_apply]
  have hqm : q₀.val * M + m₀.val < L * M := blockIndex_lt L M q₀ m₀
  have hidx : finProdFinEquiv (q₀, m₀) = ⟨q₀.val * M + m₀.val, hqm⟩ :=
    finProdFinEquiv_eq_mk L M q₀ m₀
  rw [hidx, ZMod.blockUnnormalizedIDFT_eq_sum_fin X q₀.isLt m₀.isLt hqm]
  rw [Finset.sum_eq_single q₀, Finset.sum_eq_single m₀]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hidx, Pi.single_eq_same, pdftTwiddle_apply, smul_eq_mul, mul_comm]
  · intro m _ hm
    refine Finset.sum_eq_zero fun l _ ↦ Pi.single_eq_of_ne ?_ _
    intro heq
    rw [← hidx] at heq
    exact hm (Prod.mk.inj (finProdFinEquiv.injective heq.symm)).2
  · intro hm₀
    exact absurd (Finset.mem_univ m₀) hm₀
  · intro q _ hq
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦ Pi.single_eq_of_ne ?_ _
    intro heq
    rw [← hidx] at heq
    exact hq (Prod.mk.inj (finProdFinEquiv.injective heq.symm)).1
  · intro hq₀
    exact absurd (Finset.mem_univ q₀) hq₀

/-- Applying $L^{-1} \cdot \mathrm{blockDFT}$ to the output of `pdftRun L M X` recovers `X`. -/
theorem inv_smul_blockDFT_pdftRun (L M : ℕ) [NeZero L] (X : Fin (L * M) → ℂ) :
    (L : ℂ)⁻¹ • ZMod.blockDFT (pdftRun L M X) = X := by
  rw [pdftRun_eq_blockUnnormalizedIDFT, ZMod.inv_smul_blockDFT_blockUnnormalizedIDFT]

/-- Exact inner-body execution count of the triple nested PDFT loop over `q : Fin L`, `m : Fin M`,
and `l : Fin L`. -/
def pdftLoopIterations (L M : ℕ) : ℕ :=
  Fin.foldl L
    (fun c _ ↦ Fin.foldl M (fun c _ ↦ Fin.foldl L (fun c _ ↦ c + 1) c) c)
    0

/-- Definitional equality for `pdftLoopIterations`. -/
theorem pdftLoopIterations_def (L M : ℕ) :
    pdftLoopIterations L M =
      Fin.foldl L
        (fun c _ ↦ Fin.foldl M (fun c _ ↦ Fin.foldl L (fun c _ ↦ c + 1) c) c)
        0 := by
  rfl

/-- The triple nested PDFT loop executes its body $M L^2$ times, performing $M L^2$ complex
multiplications and $M L^2$ complex additions. -/
@[simp]
theorem pdftLoopIterations_eq (L M : ℕ) : pdftLoopIterations L M = M * L ^ 2 := by
  rw [pdftLoopIterations_def]
  have h1 (c : ℕ) : Fin.foldl L (fun c _ ↦ c + 1) c = c + L := by
    simpa using foldl_add_eq_sum L (fun _ ↦ 1) c
  have h2 (c : ℕ) : Fin.foldl M (fun c _ ↦ c + L) c = c + M * L := by
    simpa using foldl_add_eq_sum M (fun _ ↦ L) c
  simp_rw [h1, h2]
  have h3 := foldl_add_eq_sum L (fun _ ↦ M * L) 0
  simp only [zero_add, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h3
  rw [h3]
  ring

private noncomputable def pdftGate (L M : ℕ) [NeZero L]
    (k : Fin (2 * M * L ^ 2)) : ArithGate (L * M) k.val :=
  let idx : Fin (L * M) :=
    ⟨k.val / (2 * L), by
      have hlt : k.val < (L * M) * (2 * L) := by
        calc k.val < 2 * M * L ^ 2 := k.isLt
          _ = (L * M) * (2 * L) := by ring
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm (L * M) (2 * L) ▸ hlt)⟩
  let qm := finProdFinEquiv.symm idx
  let r := k.val % (2 * L)
  have hr : r < 2 * L := Nat.mod_lt k.val (Nat.mul_pos (by decide) (NeZero.pos L))
  let l : Fin L := ⟨r / 2, by omega⟩
  if hpar : k.val % 2 = 0 then
    .mul (.input (finProdFinEquiv (l, qm.2))) (.const (pdftTwiddle L qm.1 l))
  else if _hl0 : r / 2 = 0 then
    .add (.const 0) (.gate ⟨k.val - 1, by omega⟩)
  else
    .add (.gate ⟨k.val - 2, by
      have hdiv : k.val = 2 * L * (k.val / (2 * L)) + r := (Nat.div_add_mod k.val (2 * L)).symm
      omega⟩) (.gate ⟨k.val - 1, by omega⟩)

/-- Explicit acyclic straight-line arithmetic circuit over $\mathbb{C}$ implementing the PDFT
algorithm on `Fin (L * M) → ℂ` using $2 M L^2$ binary gates ($M L^2$ multiplications and $M L^2$
additions). -/
noncomputable def pdftCircuit (L M : ℕ) [NeZero L] : ArithCircuit (L * M) where
  size := 2 * M * L ^ 2
  gates := pdftGate L M
  output idx :=
    .gate ⟨2 * L * idx.val + 2 * (L - 1) + 1, by
      have hL : 1 ≤ L := NeZero.pos L
      have hidx : idx.val + 1 ≤ L * M := idx.isLt
      calc 2 * L * idx.val + 2 * (L - 1) + 1
          < 2 * L * idx.val + 2 * L := by omega
        _ = 2 * L * (idx.val + 1) := by ring
        _ ≤ 2 * L * (L * M) := Nat.mul_le_mul_left (2 * L) hidx
        _ = 2 * M * L ^ 2 := by ring⟩

/-- Total binary gate count of `pdftCircuit L M`. -/
@[simp]
theorem pdftCircuit_size (L M : ℕ) [NeZero L] :
    (pdftCircuit L M).size = 2 * M * L ^ 2 := by rfl

private lemma pdftCircuit_gates (L M : ℕ) [NeZero L]
    (k : Fin (pdftCircuit L M).size) :
    (pdftCircuit L M).gates k = pdftGate L M k := rfl

private lemma pdftCircuit_output (L M : ℕ) [NeZero L] (idx : Fin (L * M)) :
    (pdftCircuit L M).output idx =
      .gate ⟨2 * L * idx.val + 2 * (L - 1) + 1, by
        rw [pdftCircuit_size]
        have hL : 1 ≤ L := NeZero.pos L
        have hidx : idx.val + 1 ≤ L * M := idx.isLt
        calc 2 * L * idx.val + 2 * (L - 1) + 1
            < 2 * L * idx.val + 2 * L := by omega
          _ = 2 * L * (idx.val + 1) := by ring
          _ ≤ 2 * L * (L * M) := Nat.mul_le_mul_left (2 * L) hidx
          _ = 2 * M * L ^ 2 := by ring⟩ := rfl

private lemma pdftCircuit_gateValAux_mul (L M : ℕ) [NeZero L]
    (X : Fin (L * M) → ℂ) (idx : Fin (L * M)) {l : ℕ} (hl : l < L) :
    (pdftCircuit L M).gateValAux X (2 * L * idx.val + 2 * l) =
      X (finProdFinEquiv (⟨l, hl⟩, (finProdFinEquiv.symm idx).2)) *
        pdftTwiddle L (finProdFinEquiv.symm idx).1 ⟨l, hl⟩ := by
  have hk : 2 * L * idx.val + 2 * l < (pdftCircuit L M).size := by
    rw [pdftCircuit_size]
    have hidx : idx.val + 1 ≤ L * M := idx.isLt
    calc 2 * L * idx.val + 2 * l < 2 * L * idx.val + 2 * L := by omega
      _ = 2 * L * (idx.val + 1) := by ring
      _ ≤ 2 * L * (L * M) := Nat.mul_le_mul_left (2 * L) hidx
      _ = 2 * M * L ^ 2 := by ring
  rw [(pdftCircuit L M).gateValAux_of_lt X hk, pdftCircuit_gates]
  have h2L : 0 < 2 * L := Nat.mul_pos (by decide) (NeZero.pos L)
  have hdiv : (2 * L * idx.val + 2 * l) / (2 * L) = idx.val := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ h2L, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (2 * L * idx.val + 2 * l) % (2 * L) = 2 * l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hpar : (2 * L * idx.val + 2 * l) % 2 = 0 := by
    rw [show 2 * L * idx.val + 2 * l = 2 * (L * idx.val + l) by ring]; omega
  have hidx_eq : (⟨(2 * L * idx.val + 2 * l) / (2 * L),
      by
        have hlt : 2 * L * idx.val + 2 * l < (L * M) * (2 * L) := by
          calc 2 * L * idx.val + 2 * l < 2 * M * L ^ 2 := hk
            _ = (L * M) * (2 * L) := by ring
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm (L * M) (2 * L) ▸ hlt)⟩ : Fin (L * M)) = idx :=
    Fin.ext hdiv
  have hl_eq : (⟨((2 * L * idx.val + 2 * l) % (2 * L)) / 2,
      by
        have hr := Nat.mod_lt (2 * L * idx.val + 2 * l) h2L
        omega⟩ : Fin L) = ⟨l, hl⟩ := by
    apply Fin.ext
    dsimp only
    rw [hmod]
    omega
  dsimp only [pdftGate]
  rw [dite_eq_left hpar]
  simp only [ArithGate.evalWith_mul, ArithWire.evalWith_input, ArithWire.evalWith_const,
    hidx_eq, hl_eq]

private lemma pdftCircuit_gateValAux_add (L M : ℕ) [NeZero L]
    (X : Fin (L * M) → ℂ) (idx : Fin (L * M)) :
    ∀ l : ℕ, l < L →
      (pdftCircuit L M).gateValAux X (2 * L * idx.val + 2 * l + 1) =
        ∑ j ∈ Finset.range (l + 1),
          if hj : j < L then
            X (finProdFinEquiv (⟨j, hj⟩, (finProdFinEquiv.symm idx).2)) *
              pdftTwiddle L (finProdFinEquiv.symm idx).1 ⟨j, hj⟩
          else 0 := by
  intro l hl
  induction l with
  | zero =>
    have hk : 2 * L * idx.val + 2 * 0 + 1 < (pdftCircuit L M).size := by
      rw [pdftCircuit_size]
      have hidx : idx.val + 1 ≤ L * M := idx.isLt
      calc 2 * L * idx.val + 2 * 0 + 1 < 2 * L * idx.val + 2 * L := by omega
        _ = 2 * L * (idx.val + 1) := by ring
        _ ≤ 2 * L * (L * M) := Nat.mul_le_mul_left (2 * L) hidx
        _ = 2 * M * L ^ 2 := by ring
    rw [(pdftCircuit L M).gateValAux_of_lt X hk, pdftCircuit_gates]
    have hmod : (2 * L * idx.val + 2 * 0 + 1) % (2 * L) = 1 := by
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    have hpar : (2 * L * idx.val + 2 * 0 + 1) % 2 ≠ 0 := by
      rw [show 2 * L * idx.val + 2 * 0 + 1 = 2 * (L * idx.val) + 1 by ring]; omega
    have hl0 : ((2 * L * idx.val + 2 * 0 + 1) % (2 * L)) / 2 = 0 := by rw [hmod]
    dsimp only [pdftGate]
    rw [dite_eq_right hpar, dite_eq_left hl0]
    simp only [ArithGate.evalWith_add, ArithWire.evalWith_const, ArithWire.evalWith_gate, zero_add,
      Nat.add_sub_cancel, Finset.sum_range_one, dite_eq_left hl]
    exact pdftCircuit_gateValAux_mul L M X idx hl
  | succ l' ih =>
    have hl' : l' < L := by omega
    have hk : 2 * L * idx.val + 2 * (l' + 1) + 1 < (pdftCircuit L M).size := by
      rw [pdftCircuit_size]
      have hidx : idx.val + 1 ≤ L * M := idx.isLt
      calc 2 * L * idx.val + 2 * (l' + 1) + 1 < 2 * L * idx.val + 2 * L := by omega
        _ = 2 * L * (idx.val + 1) := by ring
        _ ≤ 2 * L * (L * M) := Nat.mul_le_mul_left (2 * L) hidx
        _ = 2 * M * L ^ 2 := by ring
    rw [(pdftCircuit L M).gateValAux_of_lt X hk, pdftCircuit_gates]
    have hmod : (2 * L * idx.val + 2 * (l' + 1) + 1) % (2 * L) = 2 * (l' + 1) + 1 := by
      have hassoc : 2 * L * idx.val + 2 * (l' + 1) + 1 =
          (2 * (l' + 1) + 1) + 2 * L * idx.val := by ring
      rw [hassoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpar : (2 * L * idx.val + 2 * (l' + 1) + 1) % 2 ≠ 0 := by
      rw [show 2 * L * idx.val + 2 * (l' + 1) + 1 = 2 * (L * idx.val + l' + 1) + 1 by ring]; omega
    have hl0 : ((2 * L * idx.val + 2 * (l' + 1) + 1) % (2 * L)) / 2 ≠ 0 := by
      rw [hmod]; omega
    dsimp only [pdftGate]
    rw [dite_eq_right hpar, dite_eq_right hl0]
    simp only [ArithGate.evalWith_add, ArithWire.evalWith_gate]
    have hsub2 : 2 * L * idx.val + 2 * (l' + 1) + 1 - 2 = 2 * L * idx.val + 2 * l' + 1 := by
      omega
    have hsub1 : 2 * L * idx.val + 2 * (l' + 1) + 1 - 1 = 2 * L * idx.val + 2 * (l' + 1) := by
      omega
    rw [hsub2, hsub1, ih hl', pdftCircuit_gateValAux_mul L M X idx hl,
      Finset.sum_range_succ _ (l' + 1), dite_eq_left hl]

/-- `pdftCircuit L M` evaluates on every input `X : Fin (L * M) → ℂ` to
`ZMod.blockUnnormalizedIDFT X`. -/
theorem pdftCircuit_eval (L M : ℕ) [NeZero L] (X : Fin (L * M) → ℂ) :
    (pdftCircuit L M).eval X = ZMod.blockUnnormalizedIDFT X := by
  ext idx
  rw [ArithCircuit.eval_apply, pdftCircuit_output, ArithCircuit.wireVal_gate]
  have hL : 0 < L := NeZero.pos L
  have hpred : L - 1 < L := Nat.sub_lt hL (by decide)
  rw [pdftCircuit_gateValAux_add L M X idx (L - 1) hpred, Nat.sub_add_cancel hL]
  obtain ⟨⟨q, m⟩, hqm_eq⟩ := finProdFinEquiv.surjective idx
  have hsymm : finProdFinEquiv.symm idx = (q, m) := by
    rw [← hqm_eq, Equiv.symm_apply_apply]
  rw [hsymm, ← hqm_eq]
  have hqm_lt : q.val * M + m.val < L * M := blockIndex_lt L M q m
  have hfin : finProdFinEquiv (q, m) = ⟨q.val * M + m.val, hqm_lt⟩ :=
    finProdFinEquiv_eq_mk L M q m
  rw [hfin, ZMod.blockUnnormalizedIDFT_eq_sum_range X q.isLt m.isLt hqm_lt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j < L
  · simp [hj, pdftTwiddle_apply, smul_eq_mul, mul_comm]
  · simp [hj]

private lemma pdftGate_isMul (L M : ℕ) [NeZero L] (k : Fin (2 * M * L ^ 2)) :
    (pdftGate L M k).isMul = decide (k.val % 2 = 0) := by
  dsimp only [pdftGate]
  by_cases hpar : k.val % 2 = 0
  · rw [dite_eq_left hpar]; simp [hpar]
  · rw [dite_eq_right hpar]; split_ifs <;> simp [hpar]

private lemma pdftGate_isSub (L M : ℕ) [NeZero L] (k : Fin (2 * M * L ^ 2)) :
    (pdftGate L M k).isSub = false := by
  dsimp only [pdftGate]
  split_ifs <;> simp

private lemma pdftGate_inputReads (L M : ℕ) [NeZero L] (k : Fin (2 * M * L ^ 2)) :
    (pdftGate L M k).inputReads = if k.val % 2 = 0 then 1 else 0 := by
  dsimp only [pdftGate]
  by_cases hpar : k.val % 2 = 0
  · rw [dite_eq_left hpar]; simp [hpar]
  · rw [dite_eq_right hpar]; split_ifs <;> simp

/-- `pdftCircuit L M` contains $M L^2$ complex multiplication gates. -/
@[simp]
theorem pdftCircuit_mulCount (L M : ℕ) [NeZero L] :
    (pdftCircuit L M).mulCount = M * L ^ 2 := by
  have hsize : (pdftCircuit L M).size = 2 * (M * L ^ 2) := by
    rw [pdftCircuit_size]; ring
  let emb : Fin (M * L ^ 2) ↪ Fin (pdftCircuit L M).size :=
    ⟨fun j ↦ ⟨2 * j.val, by omega⟩,
     fun j₁ j₂ h ↦ by
      apply Fin.ext
      have hv : 2 * j₁.val = 2 * j₂.val := congrArg Fin.val h
      omega⟩
  rw [ArithCircuit.mulCount_def]
  have hfilter : (Finset.univ.filter fun k : Fin (pdftCircuit L M).size ↦
      ((pdftCircuit L M).gates k).isMul) =
      (Finset.univ : Finset (Fin (M * L ^ 2))).map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    have hisMul : ((pdftCircuit L M).gates k).isMul = true ↔ k.val % 2 = 0 := by
      let k' : Fin (2 * M * L ^ 2) := ⟨k.val, lt_of_lt_of_eq k.isLt (pdftCircuit_size L M)⟩
      change (pdftGate L M k').isMul = true ↔ k.val % 2 = 0
      rw [pdftGate_isMul]
      simp [k']
    rw [hisMul]
    constructor
    · intro heven
      refine ⟨⟨k.val / 2, ?_⟩, ?_⟩
      · have hk : k.val < (pdftCircuit L M).size := k.isLt
        omega
      · apply Fin.ext
        change 2 * (k.val / 2) = k.val
        omega
    · rintro ⟨j, hj⟩
      have hv : 2 * j.val = k.val := congrArg Fin.val hj
      omega
  rw [hfilter, Finset.card_map, Finset.card_fin]

/-- `pdftCircuit L M` uses zero subtraction gates. -/
@[simp]
theorem pdftCircuit_subCount (L M : ℕ) [NeZero L] :
    (pdftCircuit L M).subCount = 0 := by
  rw [ArithCircuit.subCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  rw [pdftCircuit_gates]
  have hg := pdftGate_isSub L M ⟨k.val, lt_of_lt_of_eq k.isLt (pdftCircuit_size L M)⟩
  change (pdftGate L M ⟨k.val, lt_of_lt_of_eq k.isLt (pdftCircuit_size L M)⟩).isSub ≠ true
  rw [hg]
  decide

/-- `pdftCircuit L M` contains $M L^2$ complex addition gates. -/
@[simp]
theorem pdftCircuit_addCount (L M : ℕ) [NeZero L] :
    (pdftCircuit L M).addCount = M * L ^ 2 := by
  have htot := (pdftCircuit L M).addCount_add_subCount_add_mulCount
  have h2 : 2 * M * L ^ 2 = 2 * (M * L ^ 2) := by ring
  rw [pdftCircuit_subCount, pdftCircuit_mulCount, pdftCircuit_size, h2] at htot
  omega

/-- `pdftCircuit L M` performs $M L^2$ primary input wire reads across all gates and outputs. -/
@[simp]
theorem pdftCircuit_inputReads (L M : ℕ) [NeZero L] :
    (pdftCircuit L M).inputReads = M * L ^ 2 := by
  rw [ArithCircuit.inputReads_def]
  have hout : ∑ k : Fin (L * M), ((pdftCircuit L M).output k).inputReads = 0 := by
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [pdftCircuit_output, ArithWire.inputReads_gate]
  have hgate : ∑ k : Fin (pdftCircuit L M).size, ((pdftCircuit L M).gates k).inputReads =
      (pdftCircuit L M).mulCount := by
    rw [ArithCircuit.mulCount_def]
    have hterm (k : Fin (pdftCircuit L M).size) :
        ((pdftCircuit L M).gates k).inputReads =
          if ((pdftCircuit L M).gates k).isMul then 1 else 0 := by
      let k' : Fin (2 * M * L ^ 2) := ⟨k.val, lt_of_lt_of_eq k.isLt (pdftCircuit_size L M)⟩
      change (pdftGate L M k').inputReads = if (pdftGate L M k').isMul then 1 else 0
      rw [pdftGate_inputReads, pdftGate_isMul]
      by_cases hpar : k.val % 2 = 0 <;> simp [k', hpar]
    simp_rw [hterm]
    simp [Finset.sum_boole]
  rw [hout, add_zero, hgate, pdftCircuit_mulCount]

end ImperativePDFT

section ScalableThroughput

/-- Complex multiplication count $T_{PDFT}(L, N) = L N$ of the PDFT algorithm for an $N$-subcarrier
V-OFDM symbol partitioned into $L$ vector blocks ($L^2 (N / L) = L N$). -/
noncomputable def pdftMulComplexity (L N : ℕ) : ℝ :=
  (L : ℝ) * (N : ℝ)

/-- Definitional equality for `pdftMulComplexity`. -/
theorem pdftMulComplexity_def (L N : ℕ) :
    pdftMulComplexity L N = (L : ℝ) * (N : ℝ) := by rfl

@[simp, grind =]
theorem pdftMulComplexity_apply (L N : ℕ) :
    pdftMulComplexity L N = (L : ℝ) * (N : ℝ) := by rfl

/-- The complex multiplication gate count of `pdftCircuit L M` equals both $L^2 M$ and
`pdftMulComplexity L (L * M)`. -/
theorem pdftCircuit_mulCount_cast_eq (L M : ℕ) [NeZero L] :
    ((pdftCircuit L M).mulCount : ℝ) = ((L ^ 2 * M : ℕ) : ℝ) ∧
      ((pdftCircuit L M).mulCount : ℝ) = pdftMulComplexity L (L * M) := by
  rw [pdftCircuit_mulCount, pdftMulComplexity_apply]
  constructor <;> · push_cast; ring

/-- Along V-OFDM subcarrier counts $N_M = L M$ with fixed block count $L \ge 1$, the ratio
$\frac{N_M}{L^2 M}$ converges to $1 / L > 0$ as $M \to \infty$. -/
theorem tendsto_vofdm_ratio_atTop {L : ℕ} (hL : 1 ≤ L) :
    0 < 1 / (L : ℝ) ∧
      Filter.Tendsto (fun M : ℕ ↦ ((L * M : ℕ) : ℝ) / ((L ^ 2 * M : ℕ) : ℝ))
        Filter.atTop (nhds (1 / (L : ℝ))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨div_pos one_pos hLpos, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLr : (L : ℝ) ≠ 0 := hLpos.ne'
  push_cast
  field_simp [hLr, hMr]

/-- Along V-OFDM subcarrier counts $N_M = L M$ with fixed block count $L \ge 1$, the constant-mapper
spectro-computational throughput $\frac{(L M) d}{c (L^2 M)}$ converges to $\frac{d}{c L}$ as
$M \to \infty$, which is strictly positive whenever $d > 0$ and $c > 0$. -/
theorem tendsto_vofdm_scThroughput_atTop {L : ℕ} (hL : 1 ≤ L) (d c : ℝ) :
    Filter.Tendsto
        (fun M : ℕ ↦ ((L * M : ℕ) : ℝ) * d / (c * ((L ^ 2 * M : ℕ) : ℝ)))
        Filter.atTop (nhds (d / (c * (L : ℝ)))) ∧
      (0 < d → 0 < c → 0 < d / (c * (L : ℝ))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨tendsto_const_nhds.congr' ?_, fun hd hc ↦ div_pos hd (mul_pos hc hLpos)⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLr : (L : ℝ) ≠ 0 := hLpos.ne'
  by_cases hc : c = 0
  · simp [hc]
  · push_cast
    field_simp [hLr, hMr, hc]

/-- For any fixed block count $L \ge 1$, `pdftMulComplexity L` satisfies the DFT capacity-complexity
scalability condition `IsSCScalable` with limit $1 / L > 0$. -/
theorem isSCScalable_pdftMulComplexity {L : ℕ} (hL : 1 ≤ L) :
    IsSCScalable (pdftMulComplexity L) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [isSCScalable_iff]
  refine ⟨1 / (L : ℝ), div_pos one_pos hLpos, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLr : (L : ℝ) ≠ 0 := hLpos.ne'
  rw [pdftMulComplexity_apply]
  field_simp [hLr, hNr]

/-- For any fixed block count $L \ge 1$, positive bit load $d > 0$, and positive multiplication
cost $c > 0$, `pdftMulComplexity L` achieves non-nullifying spectro-computational throughput. -/
theorem nonNullifyingSC_pdftMulComplexity {L : ℕ} (hL : 1 ≤ L) {d c : ℝ}
    (hd : 0 < d) (hc : 0 < c) :
    NonNullifyingSC (pdftMulComplexity L) d c := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [nonNullifyingSC_iff]
  refine ⟨d / (c * (L : ℝ)), div_pos hd (mul_pos hc hLpos), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLr : (L : ℝ) ≠ 0 := hLpos.ne'
  have hcr : c ≠ 0 := hc.ne'
  rw [scThroughputConst_apply, pdftMulComplexity_apply]
  have heq : (N : ℝ) * d / (c * ((L : ℝ) * (N : ℝ))) = d / (c * (L : ℝ)) := by
    field_simp [hLr, hNr, hcr]
  exact heq.ge

/-- Parameterizing the block count $L(N) = \Theta(1)$ makes `N ↦ pdftMulComplexity (L N) N` grow as
$\Theta(N)$. -/
theorem isTheta_pdftMulComplexity_of_isTheta_const {L : ℕ → ℕ}
    (hL : (fun N : ℕ ↦ (L N : ℝ)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun N : ℕ ↦ pdftMulComplexity (L N) N) =Θ[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  obtain ⟨⟨B, hBpos, hB⟩, ⟨A, hApos, hA⟩⟩ :=
    And.intro (Asymptotics.isBigO_iff'.mp hL.1) (Asymptotics.isBigO_iff'.mp hL.2)
  constructor
  · rw [Asymptotics.isBigO_iff']
    refine ⟨B, hBpos, ?_⟩
    filter_upwards [hB] with N hBN
    rw [pdftMulComplexity_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg N)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (L N)), abs_one,
      mul_one] at hBN
    exact mul_le_mul_of_nonneg_right hBN (Nat.cast_nonneg N)
  · rw [Asymptotics.isBigO_iff']
    refine ⟨A, hApos, ?_⟩
    filter_upwards [hA] with N hAN
    rw [pdftMulComplexity_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      abs_of_nonneg (Nat.cast_nonneg (L N))] at hAN
    have hmul := mul_le_mul_of_nonneg_right hAN (Nat.cast_nonneg N)
    linarith

/-- Scalable throughput of the parameterized DFT algorithm under $L(N) = \Theta(1)$: for any
complexity profile $T_{PDFT}$ that is eventually positive and $O(L(N) \cdot N)$, $T_{PDFT}$ is
$O(N)$ and achieves `NonNullifyingSC T_PDFT d c` whenever $d > 0$ and $c > 0$. -/
theorem nonNullifyingSC_of_isTheta_const {L : ℕ → ℕ} {T_PDFT : ℕ → ℝ}
    (hL : (fun N : ℕ ↦ (L N : ℝ)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < T_PDFT N)
    (hub : T_PDFT =O[Filter.atTop] (fun N : ℕ ↦ (L N : ℝ) * (N : ℝ)))
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    T_PDFT =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) ∧ NonNullifyingSC T_PDFT d c := by
  have hTheta := isTheta_pdftMulComplexity_of_isTheta_const hL
  have hBigO : T_PDFT =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) :=
    hub.trans hTheta.1
  refine ⟨hBigO, ?_⟩
  rw [nonNullifyingSC_iff]
  obtain ⟨C, hCpos, hC⟩ := Asymptotics.isBigO_iff'.mp hBigO
  refine ⟨d / (c * C), div_pos hd (mul_pos hc hCpos), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hpos, hC] with N hN hTN hCN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hTN, abs_of_pos hNpos] at hCN
  rw [scThroughputConst_apply]
  have hden_pos : 0 < c * T_PDFT N := mul_pos hc hTN
  have hden_le : c * T_PDFT N ≤ c * (C * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hCN hc.le
  calc d / (c * C)
      = ((N : ℝ) * d) / (c * (C * (N : ℝ))) := by
        have hNr : (N : ℝ) ≠ 0 := hNpos.ne'
        have hcr : c ≠ 0 := hc.ne'
        have hCr : C ≠ 0 := hCpos.ne'
        field_simp [hNr, hcr, hCr]
    _ ≤ ((N : ℝ) * d) / (c * T_PDFT N) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Explicit quantitative throughput lower bound under bounded parameterization
$1 \le L_{\min} \le L(N) \le L_{\max}$ and $0 < T_{PDFT}(N) \le \alpha L(N) N$: eventually
$SC_{DFT}(N) \ge \frac{d}{c \alpha L_{\max}} > 0$. -/
theorem nonNullifyingSC_of_eventually_bdd_parameter {L : ℕ → ℕ} {T_PDFT : ℕ → ℝ}
    {L_min L_max : ℕ} (hLmin : 1 ≤ L_min)
    (hbdd : ∀ᶠ N : ℕ in Filter.atTop, L_min ≤ L N ∧ L N ≤ L_max)
    {α : ℝ} (hα : 0 < α)
    (hT : ∀ᶠ N : ℕ in Filter.atTop, 0 < T_PDFT N ∧ T_PDFT N ≤ α * (L N : ℝ) * (N : ℝ))
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    0 < d / (c * α * (L_max : ℝ)) ∧
      (∀ᶠ N : ℕ in Filter.atTop,
        d / (c * α * (L_max : ℝ)) ≤ scThroughputConst T_PDFT d c N) ∧
      NonNullifyingSC T_PDFT d c := by
  have hLmax_ge : 1 ≤ L_max := by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbdd
    exact hLmin.trans ((hN₀ N₀ le_rfl).1.trans (hN₀ N₀ le_rfl).2)
  have hLmax_pos : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hLmax_ge
  have hkpos : 0 < d / (c * α * (L_max : ℝ)) :=
    div_pos hd (mul_pos (mul_pos hc hα) hLmax_pos)
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      d / (c * α * (L_max : ℝ)) ≤ scThroughputConst T_PDFT d c N := by
    filter_upwards [Filter.eventually_ge_atTop 1, hbdd, hT] with N hN hLN hTN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hLle : (L N : ℝ) ≤ (L_max : ℝ) := Nat.cast_le.mpr hLN.2
    have hTle : T_PDFT N ≤ α * (L_max : ℝ) * (N : ℝ) := by
      calc T_PDFT N ≤ α * (L N : ℝ) * (N : ℝ) := hTN.2
        _ ≤ α * (L_max : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLle hα.le) hNpos.le
    rw [scThroughputConst_apply]
    calc d / (c * α * (L_max : ℝ))
        = ((N : ℝ) * d) / (c * (α * (L_max : ℝ) * (N : ℝ))) := by
          have hNr : (N : ℝ) ≠ 0 := hNpos.ne'
          have hcr : c ≠ 0 := hc.ne'
          have hαr : α ≠ 0 := hα.ne'
          have hLmr : (L_max : ℝ) ≠ 0 := hLmax_pos.ne'
          field_simp [hNr, hcr, hαr, hLmr]
      _ ≤ ((N : ℝ) * d) / (c * T_PDFT N) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc hTN.1)
            (mul_le_mul_of_nonneg_left hTle hc.le)
  exact ⟨hkpos, hev, (nonNullifyingSC_iff T_PDFT d c).mpr ⟨d / (c * α * (L_max : ℝ)), hkpos, hev⟩⟩

end ScalableThroughput

end Papers.arxiv_2012_07497
