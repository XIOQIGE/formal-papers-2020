module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06471.CpsdRank

import PaperLib.Probability.Concentration.GaussianInnerProjection

/-!
# Approximate Completely Positive Semidefinite Rank

This module formalizes Section 3 (*Main Result*, lines 341–418) of Paria Abbasi, Andreas Klingler,
and Tim Netzer, *Approximate Completely Positive Semidefinite Rank* (`arXiv:2012.06471`,
`main.tex`):

1. **Main cpsd-rank approximation**: every $M = (\langle A_i, A_j \rangle)_{i,j=1}^n \in
   \mathcal{CPSD}^n$ with $\ell = \max_i \mathrm{tr}(A_i)$ and $L = \max_i M_{ii}$ admits, for all
   $0 < \varepsilon < \frac{1}{2} \min\{\ell^2, L\}$ (and $0 < \varepsilon < \frac{1}{2} \ell^2$),
   $N \in \mathcal{CPSD}^n$ with $|M_{ij} - N_{ij}| < \varepsilon$ and $\mathrm{cpsd\text{-}rank}(N)
   \le \min\bigl\{n \lceil 9 L \ell^2 / (2 \varepsilon^2) \rceil,\,
   (6 \ell)^4 \log(n \lceil 18 L \ell^2 / \varepsilon^2 \rceil + 1) / \varepsilon^2\bigr\}$.
2. **Completely positive rank approximation**: for nonnegative $v_i \in \mathbb{R}_+^d$ (diagonal
   $A_i = \mathrm{diag}(v_i)$), top-$k$ coordinate truncation yields $N \in \mathcal{CP}^n$ with
   $\mathrm{cp\text{-}rank}(N) \le n \lceil 9 L \ell^2 / (2 \varepsilon^2) \rceil$ and
   $|M_{ij} - N_{ij}| < \varepsilon$.
3. **Orthogonal-projection Gram representations**: for $P_i^2 = P_i \in \mathcal{S}_+^d$,
   $\mathrm{tr}(P_i) = M_{ii}$ equates $\ell = L$ for all $0 < \varepsilon < \frac{1}{2} L^2$.

## Main declarations

- `Papers.arxiv_2012_06471.exists_cpsdRank_approx_of_lt_half_sq`,
  `Papers.arxiv_2012_06471.exists_cpsdRank_approx_fintype`,
  `Papers.arxiv_2012_06471.exists_cpsdRank_approx`.
- `Papers.arxiv_2012_06471.exists_completelyPosRank_approx_of_pos`,
  `Papers.arxiv_2012_06471.exists_completelyPosRank_approx`.
- `Papers.arxiv_2012_06471.exists_cpsdRank_approx_of_proj_fintype`,
  `Papers.arxiv_2012_06471.exists_cpsdRank_approx_of_proj`.

## Source correspondence

`main.tex`, Section 3 (`\label{Sec:Main}`, lines 341–418):
- `\label{ThmMain}` (lines 344–394): `exists_cpsdRank_approx_of_lt_half_sq`,
  `exists_cpsdRank_approx_fintype`, `exists_cpsdRank_approx`.
- `\label{RemCP}` ($ii$) (lines 401–403): `exists_completelyPosRank_approx_of_pos`,
  `exists_completelyPosRank_approx`.
- `\label{Cor}` (lines 408–417): `exists_cpsdRank_approx_of_proj_fintype`,
  `exists_cpsdRank_approx_of_proj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix Matrix.SymmFrobenius

/-! ### 1. Combinatorial top-`k` tail bound and rank-one outer-product calculus -/

section PrivateHelpers

private lemma exists_finset_card_le_sum_compl_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) {ℓ : ℝ} (hsum : ∑ a, f a ≤ ℓ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset α, S.card ≤ k ∧ ∑ a ∈ Sᶜ, f a ^ 2 ≤ ℓ ^ 2 / (4 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hcard : Fintype.card α ≤ k
  · exact ⟨Finset.univ, by simpa only [Finset.card_univ] using hcard,
      by simp only [Finset.compl_univ, Finset.sum_empty]; positivity⟩
  · have hk_lt : k < Fintype.card α := not_le.mp hcard
    let P : Finset (Finset α) := Finset.powersetCard k Finset.univ
    have hP : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk_lt.le)
    obtain ⟨S₀, hS₀P, hS₀max⟩ := P.exists_max_image (fun S ↦ ∑ a ∈ S, f a) hP
    have hS₀_card : S₀.card = k := (Finset.mem_powersetCard.mp hS₀P).2
    refine ⟨S₀, hS₀_card.le, ?_⟩
    let T : ℝ := ∑ a ∈ S₀, f a
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun a _ ↦ hf a
    have hcompl_sum : ∑ b ∈ S₀ᶜ, f b ≤ ℓ - T := by linarith [Finset.sum_add_sum_compl S₀ f]
    have hfb_le : ∀ b ∈ S₀ᶜ, f b ≤ T / (k : ℝ) := fun b hb ↦ by
      have hb_not : b ∉ S₀ := Finset.mem_compl.mp hb
      have hswap : ∀ a ∈ S₀, f b ≤ f a := fun a ha ↦ by
        let S' : Finset α := insert b (S₀.erase a)
        have hb_ne : b ∉ S₀.erase a := fun h ↦ hb_not (Finset.mem_of_mem_erase h)
        have hS'P : S' ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem hb_ne, Finset.card_erase_of_mem ha, hS₀_card]; omega⟩
        have hle : ∑ x ∈ S', f x ≤ ∑ x ∈ S₀, f x := hS₀max S' hS'P
        rw [Finset.sum_insert hb_ne, ← Finset.add_sum_erase S₀ f ha] at hle; linarith
      have hsum_le : ∑ _a ∈ S₀, f b ≤ T := Finset.sum_le_sum hswap
      rw [Finset.sum_const, hS₀_card, nsmul_eq_mul] at hsum_le
      exact (le_div_iff₀ hk_pos).mpr (by linarith)
    calc ∑ b ∈ S₀ᶜ, f b ^ 2
      _ ≤ ∑ b ∈ S₀ᶜ, (T / (k : ℝ)) * f b := Finset.sum_le_sum fun b hb ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hfb_le b hb) (hf b)
      _ = (T / (k : ℝ)) * ∑ b ∈ S₀ᶜ, f b := (Finset.mul_sum ..).symm
      _ ≤ (T / (k : ℝ)) * (ℓ - T) := mul_le_mul_of_nonneg_left hcompl_sum (by positivity)
      _ ≤ ℓ ^ 2 / (4 * (k : ℝ)) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hk_pos (by positivity)]
          nlinarith [sq_nonneg (2 * T - ℓ)]

private lemma sum_univ_ite_mem {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (f : α → M) : (∑ a : α, if a ∈ S then f a else 0) = ∑ a ∈ S, f a := by
  rw [← Finset.sum_filter]; congr 1; ext a; simp

private lemma sum_fin_ite_lt_card_eq {α M : Type*} [AddCommMonoid M] (S : Finset α) {m : ℕ}
    (hm : S.card ≤ m) (e : S ≃ Fin S.card) (h : α → M) :
    (∑ t : Fin m, if ht : t.1 < S.card then h (e.symm ⟨t.1, ht⟩).1 else 0) = ∑ r ∈ S, h r := by
  let filt : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ t.1 < S.card
  have hfilt : (∑ t : Fin m, if ht : t.1 < S.card then h (e.symm ⟨t.1, ht⟩).1 else 0) =
      ∑ t ∈ filt, (if ht : t.1 < S.card then h (e.symm ⟨t.1, ht⟩).1 else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ filt) fun t _ ht_not ↦ ?_).symm
    have ht_ge : ¬ t.1 < S.card := by simpa [filt] using ht_not
    simp [ht_ge]
  rw [hfilt]
  refine (Finset.sum_bij (fun r (hr : r ∈ S) ↦
      (⟨(e ⟨r, hr⟩).1, (e ⟨r, hr⟩).2.trans_le hm⟩ : Fin m)) ?_ ?_ ?_ ?_).symm
  · intro r hr; simp [filt, (e ⟨r, hr⟩).2]
  · intro r₁ hr₁ r₂ hr₂ heq
    have hval : (e ⟨r₁, hr₁⟩).1 = (e ⟨r₂, hr₂⟩).1 := congrArg (fun z : Fin m ↦ z.1) heq
    exact congrArg Subtype.val (e.injective (Fin.ext hval))
  · intro t ht
    let q : S := e.symm ⟨t.1, (Finset.mem_filter.mp ht).2⟩
    exact ⟨q.1, q.2, by ext; simp [q]⟩
  · intro r hr
    have hlt : (e ⟨r, hr⟩).1 < S.card := (e ⟨r, hr⟩).2
    simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

private lemma abs_inner_sub_inner_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y x' y' : E} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hy : ‖y‖ ^ 2 ≤ R ^ 2) (hx' : ‖x'‖ ^ 2 ≤ R ^ 2)
    (hxx' : ‖x - x'‖ ^ 2 ≤ δ ^ 2) (hyy' : ‖y - y'‖ ^ 2 ≤ δ ^ 2) :
    |inner ℝ x y - inner ℝ x' y'| ≤ 2 * R * δ := by
  have hy_n : ‖y‖ ≤ R := le_of_sq_le_sq hy hR
  have hx'_n : ‖x'‖ ≤ R := le_of_sq_le_sq hx' hR
  have hxx'_n : ‖x - x'‖ ≤ δ := le_of_sq_le_sq hxx' hδ
  have hyy'_n : ‖y - y'‖ ≤ δ := le_of_sq_le_sq hyy' hδ
  have hdecomp : inner ℝ x y - inner ℝ x' y' = inner ℝ (x - x') y + inner ℝ x' (y - y') := by
    rw [inner_sub_left, inner_sub_right]; ring
  calc |inner ℝ x y - inner ℝ x' y'|
    _ ≤ |inner ℝ (x - x') y| + |inner ℝ x' (y - y')| := by rw [hdecomp]; exact abs_add_le _ _
    _ ≤ ‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ δ * R + R * δ := add_le_add (mul_le_mul hxx'_n hy_n (norm_nonneg _) hδ)
        (mul_le_mul hx'_n hyy'_n (norm_nonneg _) hR)
    _ = 2 * R * δ := by ring

private lemma two_mul_sqrt_mul_div_two_mul_sqrt_lt {L ℓ η : ℝ} {k : ℕ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hη : 0 < η) (hk : 9 * L * ℓ ^ 2 / (2 * η ^ 2) ≤ (k : ℝ)) :
    2 * √L * (ℓ / (2 * √(k : ℝ))) < η := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hsqrt_k : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hnn : 0 ≤ 2 * √L * (ℓ / (2 * √(k : ℝ))) := by positivity
  have hsq : (2 * √L * (ℓ / (2 * √(k : ℝ)))) ^ 2 < η ^ 2 := by
    have h1 : 2 * √L * (ℓ / (2 * √(k : ℝ))) = √L * ℓ / √(k : ℝ) := by field_simp [hsqrt_k.ne']
    rw [h1, div_pow, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hk_pos.le, div_lt_iff₀ hk_pos]
    have hk' : 9 * L * ℓ ^ 2 ≤ (k : ℝ) * (2 * η ^ 2) := (div_le_iff₀ (by positivity)).mp hk
    nlinarith [mul_pos hL (sq_pos_of_pos hℓ)]
  nlinarith

private lemma trace_vecMulVec_mul_vecMulVec {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec x.ofLp x.ofLp * Matrix.vecMulVec y.ofLp y.ofLp).trace =
      inner ℝ x y ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ p : Fin d, ∑ q : Fin d, x.ofLp p * x.ofLp q * (y.ofLp q * y.ofLp p)
    _ = ∑ p : Fin d, (y.ofLp p * x.ofLp p) * ∑ q : Fin d, y.ofLp q * x.ofLp q := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = (∑ p : Fin d, y.ofLp p * x.ofLp p) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma trace_sum_smul_vecMulVec_mul {α β : Type*} [Fintype α] [Fintype β] {d : ℕ}
    (w₁ : α → ℝ) (x₁ : α → EuclideanSpace ℝ (Fin d))
    (w₂ : β → ℝ) (x₂ : β → EuclideanSpace ℝ (Fin d)) :
    ((∑ a : α, w₁ a • Matrix.vecMulVec (x₁ a).ofLp (x₁ a).ofLp) *
      (∑ b : β, w₂ b • Matrix.vecMulVec (x₂ b).ofLp (x₂ b).ofLp)).trace =
      ∑ a : α, ∑ b : β, w₁ a * w₂ b * inner ℝ (x₁ a) (x₂ b) ^ 2 := by
  rw [Finset.sum_mul, Matrix.trace_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_vecMulVec_mul_vecMulVec]

private lemma trace_orthonormal_sum_smul_vecMulVec_mul {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c₁ c₂ : Fin d → ℝ) :
    ((∑ r : Fin d, c₁ r • Matrix.vecMulVec (u r).ofLp (u r).ofLp) *
      (∑ s : Fin d, c₂ s • Matrix.vecMulVec (u s).ofLp (u s).ofLp)).trace =
      ∑ r : Fin d, c₁ r * c₂ r := by
  rw [trace_sum_smul_vecMulVec_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · have h1 : inner ℝ (u r) (u r) = 1 := by simp
    rw [h1, one_pow, mul_one]
  · intro s _ hsr
    have h0 : inner ℝ (u r) (u s) = 0 := by
      simp [hsr.symm, orthonormal_iff_ite.mp u.orthonormal r s]
    rw [h0, zero_pow two_ne_zero, mul_zero]
  · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))

private lemma posSemidef_and_rank_sum_smul_vecMulVec {α : Type*} {d : ℕ} (S : Finset α)
    {w : α → ℝ} (hw : ∀ a ∈ S, 0 ≤ w a) (x : α → EuclideanSpace ℝ (Fin d)) :
    (∑ a ∈ S, w a • Matrix.vecMulVec (x a).ofLp (x a).ofLp).PosSemidef ∧
      (∑ a ∈ S, w a • Matrix.vecMulVec (x a).ofLp (x a).ofLp).rank ≤ S.card := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let g (p : Fin d) : EuclideanSpace ℝ (Fin S.card) :=
    WithLp.toLp 2 fun t ↦ √(w (e.symm t).1) * (x (e.symm t).1).ofLp p
  refine posSemidef_and_rank_le_iff_exists_gram.mpr ⟨g, fun p q ↦ ?_⟩
  have hlhs : (∑ a ∈ S, w a • Matrix.vecMulVec (x a).ofLp (x a).ofLp) p q =
      ∑ a ∈ S, w a * ((x a).ofLp p * (x a).ofLp q) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  have hrhs : inner ℝ (g p) (g q) =
      ∑ a ∈ S, √(w a) * (x a).ofLp q * (√(w a) * (x a).ofLp p) := by
    simp only [PiLp.inner_apply, g, RCLike.inner_apply, conj_trivial]
    rw [e.symm.sum_comp (fun a : S ↦ √(w a.1) * (x a.1).ofLp q * (√(w a.1) * (x a.1).ofLp p))]
    exact Finset.sum_coe_sort S (fun a ↦ √(w a) * (x a).ofLp q * (√(w a) * (x a).ofLp p))
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  calc w a * ((x a).ofLp p * (x a).ofLp q)
    _ = (√(w a) * √(w a)) * ((x a).ofLp p * (x a).ofLp q) := by rw [Real.mul_self_sqrt (hw a ha)]
    _ = √(w a) * (x a).ofLp q * (√(w a) * (x a).ofLp p) := by ring

private lemma spectral_sum_vecMulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hH : A.IsHermitian) :
    A = ∑ r : Fin d, hH.eigenvalues r •
      Matrix.vecMulVec (hH.eigenvectorBasis r).ofLp (hH.eigenvectorBasis r).ofLp := by
  ext p q; conv_lhs => rw [hH.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.diagonal_mul]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_trivial, IsHermitian.eigenvectorUnitary_apply]; ring

/-! ### 2. Spectral top-`k` truncation and Udell–Townsend compression -/

private lemma exists_spectral_truncation {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hM : ∀ i j, M i j = (A i * A j).trace) {k : ℕ} (hk : 1 ≤ k) :
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ S : ι → Finset (Fin d),
      (∀ i, (S i).card ≤ k) ∧
      (∀ i, ∑ r ∈ S i, (hA i).isHermitian.eigenvalues r ≤ ℓ) ∧
      ∀ i j,
        let A' := fun t ↦ ∑ r ∈ S t, (hA t).isHermitian.eigenvalues r •
          Matrix.vecMulVec ((hA t).isHermitian.eigenvectorBasis r).ofLp
            ((hA t).isHermitian.eigenvectorBasis r).ofLp
        |(A i * A j).trace - (A' i * A' j).trace| ≤ 2 * √L * (ℓ / (2 * √(k : ℝ))) := by
  intro ℓ L
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hℓ_le : ∀ i : ι, (A i).trace ≤ ℓ := fun i ↦
    Finset.le_sup' (fun t ↦ (A t).trace) (Finset.mem_univ i)
  have hL_le : ∀ i : ι, (A i * A i).trace ≤ L := fun i ↦ by
    rw [← hM i i]; exact Finset.le_sup' (fun t ↦ M t t) (Finset.mem_univ i)
  have ⟨i₀⟩ := ‹Nonempty ι›
  have hℓ_nn : 0 ≤ ℓ := (hA i₀).trace_nonneg.trans (hℓ_le i₀)
  have hL_nn : 0 ≤ L := ((hA i₀).trace_mul_nonneg (hA i₀)).trans (hL_le i₀)
  have hchoice : ∀ i : ι, ∃ S : Finset (Fin d), S.card ≤ k ∧
      ∑ r ∈ Sᶜ, ((hA i).isHermitian.eigenvalues r) ^ 2 ≤ ℓ ^ 2 / (4 * (k : ℝ)) := fun i ↦ by
    have htr : ∑ r : Fin d, (hA i).isHermitian.eigenvalues r = (A i).trace := by
      simpa using (hA i).isHermitian.trace_eq_sum_eigenvalues.symm
    exact exists_finset_card_le_sum_compl_sq_le (hA i).eigenvalues_nonneg
      (htr.trans_le (hℓ_le i)) hk
  choose S hS_card hS_tail using hchoice
  refine ⟨S, hS_card, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have htr : ∑ r : Fin d, (hA i).isHermitian.eigenvalues r = (A i).trace := by
      simpa using (hA i).isHermitian.trace_eq_sum_eigenvalues.symm
    exact (Finset.sum_le_univ_sum_of_nonneg (hA i).eigenvalues_nonneg).trans
      (htr.trans_le (hℓ_le i))
  · intro A'
    let lam (t : ι) : Fin d → ℝ := (hA t).isHermitian.eigenvalues
    let u (t : ι) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      (hA t).isHermitian.eigenvectorBasis
    have hA'_eq : ∀ t : ι, A' t = ∑ r : Fin d, (if r ∈ S t then lam t r else 0) •
        Matrix.vecMulVec (u t r).ofLp (u t r).ofLp := fun t ↦ by
      dsimp only [A', lam, u]; rw [← sum_univ_ite_mem (S t)]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    have hsub_eq : ∀ t : ι, A t - A' t = ∑ r : Fin d, (if r ∈ (S t)ᶜ then lam t r else 0) •
        Matrix.vecMulVec (u t r).ofLp (u t r).ofLp := fun t ↦ by
      rw [spectral_sum_vecMulVec (hA t).isHermitian, hA'_eq t, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : r ∈ S t <;> simp [hr, lam, u]
    have hA'_symm : ∀ t : ι, (A' t).IsSymm := fun t ↦ Matrix.isHermitian_iff_isSymm.mp
      (posSemidef_and_rank_sum_smul_vecMulVec (S t) (fun r _ ↦ (hA t).eigenvalues_nonneg r)
        (u t)).1.isHermitian
    let X (t : ι) : SymmFrobenius (Fin d) :=
      SymmFrobenius.ofIsSymm (A t) (Matrix.isHermitian_iff_isSymm.mp (hA t).isHermitian)
    let X' (t : ι) : SymmFrobenius (Fin d) := SymmFrobenius.ofIsSymm (A' t) (hA'_symm t)
    have hnorm_X : ∀ t : ι, ‖X t‖ ^ 2 ≤ (√L) ^ 2 := fun t ↦ by
      rw [SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm, Real.sq_sqrt hL_nn]
      exact hL_le t
    have hnorm_X' : ∀ t : ι, ‖X' t‖ ^ 2 ≤ (√L) ^ 2 := fun t ↦ by
      rw [SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm, Real.sq_sqrt hL_nn,
        hA'_eq t, trace_orthonormal_sum_smul_vecMulVec_mul]
      have hle_full : ∑ r : Fin d, (if r ∈ S t then lam t r else 0) *
          (if r ∈ S t then lam t r else 0) ≤ ∑ r : Fin d, lam t r * lam t r :=
        Finset.sum_le_sum fun r _ ↦ by by_cases hr : r ∈ S t <;> simp [hr, mul_self_nonneg]
      have hfull : ∑ r : Fin d, lam t r * lam t r = (A t * A t).trace := by
        conv_rhs => rw [spectral_sum_vecMulVec (hA t).isHermitian]
        exact (trace_orthonormal_sum_smul_vecMulVec_mul (u t) (lam t) (lam t)).symm
      exact hle_full.trans (hfull.trans_le (hL_le t))
    have hnorm_diff : ∀ t : ι, ‖X t - X' t‖ ^ 2 ≤ (ℓ / (2 * √(k : ℝ))) ^ 2 := fun t ↦ by
      have hδ_sq : (ℓ / (2 * √(k : ℝ))) ^ 2 = ℓ ^ 2 / (4 * (k : ℝ)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
      rw [SymmFrobenius.norm_sq_eq_trace_sq, map_sub, SymmFrobenius.toMatrix_ofIsSymm,
        SymmFrobenius.toMatrix_ofIsSymm, hsub_eq t, trace_orthonormal_sum_smul_vecMulVec_mul,
        hδ_sq]
      have htail_eq : (∑ r : Fin d, (if r ∈ (S t)ᶜ then lam t r else 0) *
          (if r ∈ (S t)ᶜ then lam t r else 0)) = ∑ r ∈ (S t)ᶜ, (lam t r) ^ 2 := by
        rw [← sum_univ_ite_mem (S t)ᶜ]
        exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : r ∈ (S t)ᶜ <;> simp [hr, sq]
      exact htail_eq ▸ hS_tail t
    have hcs := abs_inner_sub_inner_le (Real.sqrt_nonneg L) (by positivity)
      (hnorm_X j) (hnorm_X' i) (hnorm_diff i) (hnorm_diff j)
    simpa only [X, X', SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm] using hcs

private lemma pos_trace_and_diag_of_pos_sup {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hM : ∀ i j, M i j = (A i * A j).trace)
    (hℓ_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace) :
    1 ≤ d ∧ 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i := by
  have hex : ∃ i₀ : ι, 0 < (A i₀).trace := by
    by_contra! hall
    linarith [Finset.sup'_le Finset.univ_nonempty (fun i ↦ (A i).trace) fun i _ ↦ hall i]
  obtain ⟨i₀, hi₀⟩ := hex
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp at hi₀
    · exact hd_pos
  have hAi₀_ne : A i₀ ≠ 0 := fun h0 ↦ by simp [h0] at hi₀
  let X₀ : SymmFrobenius (Fin d) :=
    SymmFrobenius.ofIsSymm (A i₀) (Matrix.isHermitian_iff_isSymm.mp (hA i₀).isHermitian)
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ hAi₀_ne <| by
    have hm : X₀.toMatrix = 0 := by rw [h0, map_zero]
    rwa [SymmFrobenius.toMatrix_ofIsSymm] at hm
  have hMii_pos : 0 < M i₀ i₀ := by
    rw [hM i₀ i₀, ← SymmFrobenius.toMatrix_ofIsSymm (A i₀)
      (Matrix.isHermitian_iff_isSymm.mp (hA i₀).isHermitian), ← SymmFrobenius.norm_sq_eq_trace_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hX₀_ne)
  exact ⟨hd, hMii_pos.trans_le (Finset.le_sup' (fun i ↦ M i i) (Finset.mem_univ i₀))⟩

private lemma udellTownsend_param_bounds {ℓ ε : ℝ} {N_pts : ℕ}
    (hℓ : 0 < ℓ) (hε₀ : 0 < ε) (hε : ε < (1 / 2 : ℝ) * ℓ ^ 2) (hN : 1 ≤ N_pts) :
    let ε₂ : ℝ := -(1 / 3 : ℝ) + (1 / 3 : ℝ) * √(1 + ε / (2 * ℓ ^ 2))
    let r : ℕ := ⌈8 * Real.log ((N_pts : ℝ) + 1) / ε₂ ^ 2⌉₊
    0 < ε₂ ∧ ε₂ < 1 ∧ (6 * ε₂ + 9 * ε₂ ^ 2) * ℓ ^ 2 = ε / 2 ∧
      1 ≤ r ∧ (r : ℝ) ≤ (6 * ℓ) ^ 4 * Real.log ((N_pts : ℝ) + 1) / ε ^ 2 := by
  intro ε₂ r
  let x : ℝ := ε / (2 * ℓ ^ 2)
  have hx_pos : 0 < x := div_pos hε₀ (by positivity)
  have hx_lt : x < 1 / 4 := by dsimp only [x]; rw [div_lt_iff₀ (by positivity)]; linarith
  have h1x_pos : 0 ≤ 1 + x := by linarith
  have hsqrt_gt_one : 1 < √(1 + x) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) < 1 + x)
  have hsqrt_le : √(1 + x) ≤ 28 / 25 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hε₂_eq : ε₂ = (√(1 + x) - 1) / 3 := by dsimp [ε₂, x]; ring
  have hε₂_pos : 0 < ε₂ := by rw [hε₂_eq]; linarith
  have hε₂_lt_one : ε₂ < 1 := by rw [hε₂_eq]; linarith
  have hquad : (6 * ε₂ + 9 * ε₂ ^ 2) * ℓ ^ 2 = ε / 2 := by
    have h3 : 3 * ε₂ + 1 = √(1 + x) := by rw [hε₂_eq]; ring
    have hsq : (3 * ε₂ + 1) ^ 2 = 1 + x := by rw [h3, Real.sq_sqrt h1x_pos]
    have hexp : (3 * ε₂ + 1) ^ 2 = 9 * ε₂ ^ 2 + 6 * ε₂ + 1 := by ring
    have h69 : 6 * ε₂ + 9 * ε₂ ^ 2 = x := by linarith
    rw [h69]; dsimp only [x]; field_simp [hℓ.ne']
  have hN_cast : (2 : ℝ) ≤ (N_pts : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (N_pts : ℝ) := by exact_mod_cast hN
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h; linarith
  have hC_ge : (1 / 2 : ℝ) ≤ Real.log ((N_pts : ℝ) + 1) :=
    hlog2.trans (Real.log_le_log (by norm_num) hN_cast)
  have hC_pos : 0 < Real.log ((N_pts : ℝ) + 1) := by linarith
  have hquot_pos : 0 < 8 * Real.log ((N_pts : ℝ) + 1) / ε₂ ^ 2 := by positivity
  have hr_ge_one : 1 ≤ r := Nat.ceil_pos.mpr hquot_pos
  have hr_le : (r : ℝ) ≤ (6 * ℓ) ^ 4 * Real.log ((N_pts : ℝ) + 1) / ε ^ 2 := by
    have hceil : (r : ℝ) < 8 * Real.log ((N_pts : ℝ) + 1) / ε₂ ^ 2 + 1 :=
      Nat.ceil_lt_add_one hquot_pos.le
    have hε_eq : ε = 2 * ℓ ^ 2 * x := by dsimp only [x]; field_simp [hℓ.ne']
    have h_inv_ε₂ : 8 / ε₂ ^ 2 = 72 * (√(1 + x) + 1) ^ 2 / x ^ 2 := by
      have hprod : x = (√(1 + x) - 1) * (√(1 + x) + 1) := by
        calc x = 1 + x - 1 := by ring
          _ = √(1 + x) ^ 2 - 1 := by rw [Real.sq_sqrt h1x_pos]
          _ = (√(1 + x) - 1) * (√(1 + x) + 1) := by ring
      rw [div_eq_div_iff (sq_pos_of_pos hε₂_pos).ne' (sq_pos_of_pos hx_pos).ne']
      calc 8 * x ^ 2 = 8 * ((√(1 + x) - 1) * (√(1 + x) + 1)) ^ 2 := by rw [← hprod]
        _ = 72 * (√(1 + x) + 1) ^ 2 * ε₂ ^ 2 := by rw [hε₂_eq]; ring
    have h_lhs_coeff : (6 * ℓ) ^ 4 / ε ^ 2 = 324 / x ^ 2 := by
      rw [hε_eq]; field_simp [hℓ.ne', hx_pos.ne']; ring
    have h_gap : 2 ≤ (6 * ℓ) ^ 4 / ε ^ 2 - 8 / ε₂ ^ 2 := by
      rw [h_lhs_coeff, h_inv_ε₂, ← sub_div, le_div_iff₀ (sq_pos_of_pos hx_pos)]
      nlinarith
    have hmul := mul_le_mul h_gap hC_ge (by norm_num) (by linarith)
    have hrew : ((6 * ℓ) ^ 4 / ε ^ 2 - 8 / ε₂ ^ 2) * Real.log ((N_pts : ℝ) + 1) =
        (6 * ℓ) ^ 4 * Real.log ((N_pts : ℝ) + 1) / ε ^ 2 -
          8 * Real.log ((N_pts : ℝ) + 1) / ε₂ ^ 2 := by ring
    linarith
  exact ⟨hε₂_pos, hε₂_lt_one, hquad, hr_ge_one, hr_le⟩

private lemma abs_sq_sub_sq_le_of_udellTownsend {d r : ℕ} {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    {u u' : EuclideanSpace ℝ (Fin d)} {v v' : EuclideanSpace ℝ (Fin r)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hjl : |inner ℝ u u' - inner ℝ v v'| ≤ ε₂ * (‖u‖ ^ 2 + ‖u'‖ ^ 2 - inner ℝ u u')) :
    |inner ℝ u u' ^ 2 - inner ℝ v v' ^ 2| ≤ 6 * ε₂ + 9 * ε₂ ^ 2 := by
  have hcs : |inner ℝ u u'| ≤ 1 := by
    simpa only [hu, hu', mul_one] using abs_real_inner_le_norm u u'
  have hdiff : |inner ℝ u u' - inner ℝ v v'| ≤ 3 * ε₂ := by
    refine hjl.trans ?_; rw [hu, hu', one_pow]
    have h3 : 1 + 1 - inner ℝ u u' ≤ 3 := by linarith [(abs_le.mp hcs).1]
    exact (mul_le_mul_of_nonneg_left h3 hε₂).trans_eq (mul_comm _ _)
  have hsum : |inner ℝ u u' + inner ℝ v v'| ≤ 2 + 3 * ε₂ := by
    rw [show inner ℝ u u' + inner ℝ v v' = 2 * inner ℝ u u' - (inner ℝ u u' - inner ℝ v v') by ring]
    calc |2 * inner ℝ u u' - (inner ℝ u u' - inner ℝ v v')|
      _ ≤ |2 * inner ℝ u u'| + |inner ℝ u u' - inner ℝ v v'| := abs_sub _ _
      _ = 2 * |inner ℝ u u'| + |inner ℝ u u' - inner ℝ v v'| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * 1 + 3 * ε₂ := add_le_add (mul_le_mul_of_nonneg_left hcs (by norm_num)) hdiff
      _ = 2 + 3 * ε₂ := by ring
  calc |inner ℝ u u' ^ 2 - inner ℝ v v' ^ 2|
    _ = |(inner ℝ u u' - inner ℝ v v') * (inner ℝ u u' + inner ℝ v v')| := by congr 1; ring
    _ = |inner ℝ u u' - inner ℝ v v'| * |inner ℝ u u' + inner ℝ v v'| := abs_mul _ _
    _ ≤ (3 * ε₂) * (2 + 3 * ε₂) := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    _ = 6 * ε₂ + 9 * ε₂ ^ 2 := by ring

private lemma exists_cpsdRank_approx_jl {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix ι ι ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hM : ∀ i j, M i j = (A i * A j).trace) {ε : ℝ} (hε₀ : 0 < ε)
    (hℓ_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace)
    (hL_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i)
    (hε : ε < (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace) ^ 2) :
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix ι ι ℝ, IsCompletelyPosSemidef N ∧
      (cpsdRank N : ℝ) ≤
        (6 * ℓ) ^ 4 *
          Real.log ((Fintype.card ι : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2 ∧
      ∀ i j, |M i j - N i j| < ε := by
  intro ℓ L
  let m : ℕ := ⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨S₂, hS₂_card, hS₂_sum, hS₂_err⟩ := exists_spectral_truncation hA hM hm
  let A' (i : ι) : Matrix (Fin d) (Fin d) ℝ :=
    ∑ r ∈ S₂ i, (hA i).isHermitian.eigenvalues r •
      Matrix.vecMulVec ((hA i).isHermitian.eigenvectorBasis r).ofLp
        ((hA i).isHermitian.eigenvectorBasis r).ofLp
  have hA'_err : ∀ i j, |(A i * A j).trace - (A' i * A' j).trace| < ε / 2 := fun i j ↦ by
    have hm_le : 9 * L * ℓ ^ 2 / (2 * (ε / 2) ^ 2) ≤ (m : ℝ) := by
      rw [show 9 * L * ℓ ^ 2 / (2 * (ε / 2) ^ 2) = 18 * L * ℓ ^ 2 / ε ^ 2 by ring]
      exact Nat.le_ceil _
    exact (hS₂_err i j).trans_lt
      (two_mul_sqrt_mul_div_two_mul_sqrt_lt hL_pos hℓ_pos (half_pos hε₀) hm_le)
  let eS (i : ι) : S₂ i ≃ Fin (S₂ i).card := Fintype.equivFinOfCardEq (Fintype.card_coe (S₂ i))
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let w (i : ι) (t : Fin m) : ℝ :=
    if ht : t.1 < (S₂ i).card then (hA i).isHermitian.eigenvalues ((eS i).symm ⟨t.1, ht⟩).1 else 0
  let u (p : ι × Fin m) : EuclideanSpace ℝ (Fin d) :=
    if ht : p.2.1 < (S₂ p.1).card then
      (hA p.1).isHermitian.eigenvectorBasis ((eS p.1).symm ⟨p.2.1, ht⟩).1
    else e₀
  have hw_nn : ∀ i t, 0 ≤ w i t := fun i t ↦ by
    dsimp only [w]; split_ifs <;> simp [(hA i).eigenvalues_nonneg]
  have hw_sum : ∀ i, ∑ t : Fin m, w i t ≤ ℓ := fun i ↦
    (sum_fin_ite_lt_card_eq (S₂ i) (hS₂_card i) (eS i) (hA i).isHermitian.eigenvalues) ▸ hS₂_sum i
  have hu_norm : ∀ p : ι × Fin m, ‖u p‖ = 1 := fun p ↦ by
    dsimp only [u]; split_ifs with ht
    · exact ((hA p.1).isHermitian.eigenvectorBasis.orthonormal).1 _
    · simp [e₀]
  have hA'_pad : ∀ i, A' i =
      ∑ t : Fin m, w i t • Matrix.vecMulVec (u (i, t)).ofLp (u (i, t)).ofLp := fun i ↦ by
    let g (r : Fin d) := (hA i).isHermitian.eigenvalues r •
      Matrix.vecMulVec ((hA i).isHermitian.eigenvectorBasis r).ofLp
        ((hA i).isHermitian.eigenvectorBasis r).ofLp
    have hterm : ∀ t : Fin m, w i t • Matrix.vecMulVec (u (i, t)).ofLp (u (i, t)).ofLp =
        if ht : t.1 < (S₂ i).card then g ((eS i).symm ⟨t.1, ht⟩).1 else 0 :=
      fun t ↦ by dsimp only [w, u, g]; split_ifs <;> simp
    simp_rw [hterm]; exact (sum_fin_ite_lt_card_eq (S₂ i) (hS₂_card i) (eS i) g).symm
  have hcard_prod : Fintype.card (ι × Fin m) = Fintype.card ι * m := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hN_pts : 1 ≤ Fintype.card (ι × Fin m) := hcard_prod ▸ Nat.mul_pos Fintype.card_pos hm
  obtain ⟨hε₂_pos, hε₂_lt_one, hquad_ε₂, hr_pos, hr_le⟩ :=
    udellTownsend_param_bounds hℓ_pos hε₀ hε hN_pts
  obtain ⟨Q, hQ⟩ :=
    ProbabilityTheory.exists_linearMap_inner_sub_le_udellTownsend_fintype_ceil hε₂_pos hε₂_lt_one u
  let A'' (i : ι) := ∑ t : Fin m, w i t • Matrix.vecMulVec (Q (u (i, t))).ofLp (Q (u (i, t))).ofLp
  let N₂ : Matrix ι ι ℝ := Matrix.of fun i j ↦ (A'' i * A'' j).trace
  have hA''_psd : ∀ i, (A'' i).PosSemidef := fun i ↦
    (posSemidef_and_rank_sum_smul_vecMulVec Finset.univ (fun t _ ↦ hw_nn i t)
      fun t ↦ Q (u (i, t))).1
  have hr_nat := cpsdRank_le_of_repr (A := N₂) hr_pos hA''_psd fun _ _ ↦ rfl
  have hN₂_rank : (cpsdRank N₂ : ℝ) ≤
      (6 * ℓ) ^ 4 * Real.log ((Fintype.card ι : ℝ) * (m : ℝ) + 1) / ε ^ 2 :=
    (Nat.cast_le.mpr hr_nat).trans (by simpa only [hcard_prod, Nat.cast_mul] using hr_le)
  let ε₂ : ℝ := -(1 / 3 : ℝ) + (1 / 3 : ℝ) * √(1 + ε / (2 * ℓ ^ 2))
  have hN₂_step2 : ∀ i j, |(A' i * A' j).trace - (A'' i * A'' j).trace| ≤ ε / 2 := fun i j ↦ by
    rw [hA'_pad i, hA'_pad j, trace_sum_smul_vecMulVec_mul, trace_sum_smul_vecMulVec_mul]
    have hdiff_sum :
        (∑ a : Fin m, ∑ b : Fin m, w i a * w j b * inner ℝ (u (i, a)) (u (j, b)) ^ 2) -
          (∑ a : Fin m, ∑ b : Fin m, w i a * w j b * inner ℝ (Q (u (i, a))) (Q (u (j, b))) ^ 2) =
        ∑ a : Fin m, ∑ b : Fin m, w i a * w j b *
          (inner ℝ (u (i, a)) (u (j, b)) ^ 2 - inner ℝ (Q (u (i, a))) (Q (u (j, b))) ^ 2) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hdiff_sum]
    calc |∑ a : Fin m, ∑ b : Fin m, w i a * w j b *
            (inner ℝ (u (i, a)) (u (j, b)) ^ 2 - inner ℝ (Q (u (i, a))) (Q (u (j, b))) ^ 2)|
      _ ≤ ∑ a : Fin m, |∑ b : Fin m, w i a * w j b *
            (inner ℝ (u (i, a)) (u (j, b)) ^ 2 - inner ℝ (Q (u (i, a))) (Q (u (j, b))) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, ∑ b : Fin m, |w i a * w j b *
            (inner ℝ (u (i, a)) (u (j, b)) ^ 2 - inner ℝ (Q (u (i, a))) (Q (u (j, b))) ^ 2)| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, ∑ b : Fin m, w i a * w j b * (6 * ε₂ + 9 * ε₂ ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn i a) (hw_nn j b))]
          exact mul_le_mul_of_nonneg_left
            (abs_sq_sub_sq_le_of_udellTownsend hε₂_pos.le (hu_norm (i, a)) (hu_norm (j, b))
              (hQ (i, a) (j, b)))
            (mul_nonneg (hw_nn i a) (hw_nn j b))
      _ = ∑ a : Fin m, (w i a * (6 * ε₂ + 9 * ε₂ ^ 2)) * ∑ b : Fin m, w j b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ a : Fin m, w i a * (6 * ε₂ + 9 * ε₂ ^ 2)) * ∑ b : Fin m, w j b :=
          (Finset.sum_mul ..).symm
      _ = (6 * ε₂ + 9 * ε₂ ^ 2) * (∑ a : Fin m, w i a) * (∑ b : Fin m, w j b) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (6 * ε₂ + 9 * ε₂ ^ 2) * ℓ * ℓ := by
          have h1 : (6 * ε₂ + 9 * ε₂ ^ 2) * (∑ a : Fin m, w i a) ≤ (6 * ε₂ + 9 * ε₂ ^ 2) * ℓ :=
            mul_le_mul_of_nonneg_left (hw_sum i) (by positivity)
          exact mul_le_mul h1 (hw_sum j) (Finset.sum_nonneg fun b _ ↦ hw_nn j b) (by positivity)
      _ = ε / 2 := by rw [mul_assoc, ← sq]; exact hquad_ε₂
  refine ⟨N₂, isCompletelyPosSemidef_iff.mpr ⟨_, hr_pos, A'', hA''_psd, fun _ _ ↦ rfl⟩,
    hN₂_rank, fun i j ↦ ?_⟩
  have hsplit : M i j - N₂ i j = ((A i * A j).trace - (A' i * A' j).trace) +
      ((A' i * A' j).trace - (A'' i * A'' j).trace) := by rw [hM i j]; dsimp [N₂]; ring
  rw [hsplit]
  linarith [abs_add_le ((A i * A j).trace - (A' i * A' j).trace)
    ((A' i * A' j).trace - (A'' i * A'' j).trace), hA'_err i j, hN₂_step2 i j]

end PrivateHelpers

/-! ### 3. Main cpsd-rank approximation theorems -/

section MainTheorems

/-- **Approximate completely positive semidefinite rank (general finite-index form under
`ε < (1 / 2) * ℓ ^ 2`)**: for any completely positive semidefinite matrix `M` on a finite nonempty
index type `ι` with positive semidefinite Gram factors `A : ι → Matrix (Fin d) (Fin d) ℝ`, setting
`ℓ = sup'_i (A i).trace` and `L = sup'_i M i i`, every `0 < ε < (1 / 2) * ℓ ^ 2` admits a
completely positive semidefinite matrix `N : Matrix ι ι ℝ` with entrywise error
`|M i j - N i j| < ε` and `cpsdRank` bounded by both `|ι| * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊` and
`(6 * ℓ) ^ 4 * log (|ι| * ⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ + 1) / ε ^ 2`. -/
theorem exists_cpsdRank_approx_of_lt_half_sq {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hM : ∀ i j, M i j = (A i * A j).trace) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace) ^ 2) :
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix ι ι ℝ, IsCompletelyPosSemidef N ∧
      (cpsdRank N : ℝ) ≤ min
        ((Fintype.card ι : ℝ) * (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ))
        ((6 * ℓ) ^ 4 *
          Real.log ((Fintype.card ι : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2) ∧
      ∀ i j, |M i j - N i j| < ε := by
  intro ℓ L
  have ⟨i₀⟩ := ‹Nonempty ι›
  have hℓ_nn : 0 ≤ ℓ :=
    (hA i₀).trace_nonneg.trans (Finset.le_sup' (fun i ↦ (A i).trace) (Finset.mem_univ i₀))
  have hε_ℓ : ε < (1 / 2 : ℝ) * ℓ ^ 2 := hε
  have hℓ_pos : 0 < ℓ :=
    (eq_or_lt_of_le hℓ_nn).resolve_left fun h0 ↦ by rw [← h0] at hε_ℓ; linarith
  obtain ⟨hd, hL_pos⟩ := pos_trace_and_diag_of_pos_sup hA hM hℓ_pos
  let k₁ : ℕ := ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊
  have hk₁ : 1 ≤ k₁ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨S₁, hS₁_card, -, hS₁_err⟩ := exists_spectral_truncation hA hM hk₁
  let A₁ (i : ι) : Matrix (Fin d) (Fin d) ℝ := ∑ r ∈ S₁ i, (hA i).isHermitian.eigenvalues r •
    Matrix.vecMulVec ((hA i).isHermitian.eigenvectorBasis r).ofLp
      ((hA i).isHermitian.eigenvectorBasis r).ofLp
  let N₁ : Matrix ι ι ℝ := Matrix.of fun i j ↦ (A₁ i * A₁ j).trace
  have hA₁_pr := fun i ↦ posSemidef_and_rank_sum_smul_vecMulVec (S₁ i)
    (fun r _ ↦ (hA i).eigenvalues_nonneg r) (hA i).isHermitian.eigenvectorBasis
  have hN₁_cpsd : IsCompletelyPosSemidef N₁ :=
    isCompletelyPosSemidef_iff.mpr ⟨d, hd, A₁, fun i ↦ (hA₁_pr i).1, fun _ _ ↦ rfl⟩
  have hN₁_rank : cpsdRank N₁ ≤ Fintype.card ι * k₁ :=
    cpsdRank_le_card_mul_of_forall_rank_le hk₁ (fun i ↦ (hA₁_pr i).1)
      (fun i ↦ (hA₁_pr i).2.trans (hS₁_card i)) fun _ _ ↦ rfl
  have hN₁_err : ∀ i j, |M i j - N₁ i j| < ε := fun i j ↦ by
    rw [hM i j]
    exact (hS₁_err i j).trans_lt
      (two_mul_sqrt_mul_div_two_mul_sqrt_lt hL_pos hℓ_pos hε₀ (Nat.le_ceil _))
  obtain ⟨N₂, hN₂_cpsd, hN₂_rank, hN₂_err⟩ :=
    exists_cpsdRank_approx_jl hd hA hM hε₀ hℓ_pos hL_pos hε
  let B₁ : ℝ := (Fintype.card ι : ℝ) * (k₁ : ℝ)
  let B₂ : ℝ :=
    (6 * ℓ) ^ 4 * Real.log ((Fintype.card ι : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2
  have hN₁_B₁ : (cpsdRank N₁ : ℝ) ≤ B₁ := by dsimp [B₁]; exact_mod_cast hN₁_rank
  by_cases hcmp : B₁ ≤ B₂
  · exact ⟨N₁, hN₁_cpsd, le_min hN₁_B₁ (hN₁_B₁.trans hcmp), hN₁_err⟩
  · exact ⟨N₂, hN₂_cpsd, le_min (hN₂_rank.trans (le_of_not_ge hcmp)) hN₂_rank, hN₂_err⟩

/-- **Approximate completely positive semidefinite rank (finite-index form)**: for any completely
positive semidefinite matrix `M` on `[Fintype ι] [Nonempty ι]` with positive semidefinite Gram
factors `A : ι → Matrix (Fin d) (Fin d) ℝ`, setting `ℓ = sup'_i (A i).trace` and
`L = sup'_i M i i`, every `0 < ε < (1 / 2) * min (ℓ ^ 2) L` admits a completely positive
semidefinite approximation `N` within entrywise error `< ε` satisfying the combined rank bound. -/
theorem exists_cpsdRank_approx_fintype {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hM : ∀ i j, M i j = (A i * A j).trace) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < (1 / 2 : ℝ) * min ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace) ^ 2)
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i)) :
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix ι ι ℝ, IsCompletelyPosSemidef N ∧
      (cpsdRank N : ℝ) ≤ min
        ((Fintype.card ι : ℝ) * (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ))
        ((6 * ℓ) ^ 4 *
          Real.log ((Fintype.card ι : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2) ∧
      ∀ i j, |M i j - N i j| < ε :=
  exists_cpsdRank_approx_of_lt_half_sq hA hM hε₀
    (hε.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))

/-- **Approximate completely positive semidefinite rank**: for `M : Matrix (Fin n) (Fin n) ℝ`
(`[NeZero n]`) with positive semidefinite Gram representation
`A : Fin n → Matrix (Fin d) (Fin d) ℝ`, setting `ℓ = sup'_i (A i).trace` and `L = sup'_i M i i`,
every `0 < ε < (1 / 2) * min (ℓ ^ 2) L` admits a completely positive semidefinite matrix
`N : Matrix (Fin n) (Fin n) ℝ` with
`(cpsdRank N : ℝ) ≤ min (n * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊)
  ((6 * ℓ) ^ 4 * log (n * ⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ + 1) / ε ^ 2)` and `|M i j - N i j| < ε` for
all `i, j : Fin n`. -/
theorem exists_cpsdRank_approx {n d : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hM : ∀ i j, M i j = (A i * A j).trace) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < (1 / 2 : ℝ) * min ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace) ^ 2)
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i)) :
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPosSemidef N ∧
      (cpsdRank N : ℝ) ≤ min
        ((n : ℝ) * (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ))
        ((6 * ℓ) ^ 4 * Real.log ((n : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2) ∧
      ∀ i j, |M i j - N i j| < ε := by
  simpa only [Fintype.card_fin] using exists_cpsdRank_approx_fintype hA hM hε₀ hε

/-! ### 4. Completely positive rank approximation -/

/-- **Approximate completely positive rank (finite-index nonnegative-vector form)**: for any nonzero
completely positive matrix `M : Matrix ι ι ℝ` on `[Fintype ι] [Nonempty ι]` with entrywise
nonnegative vector factors `v : ι → Fin d → ℝ` (`M i j = ∑ k, v i k * v j k`), setting
`ℓ = sup'_i ∑ k, v i k` and `L = sup'_i M i i`, every `ε > 0` admits a completely positive matrix
`N : Matrix ι ι ℝ` with `completelyPosRank N ≤ Fintype.card ι * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊`
and `|M i j - N i j| < ε` for all `i, j : ι`. -/
theorem exists_completelyPosRank_approx_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℝ} {v : ι → Fin d → ℝ} (hv : ∀ i k, 0 ≤ v i k)
    (hM : ∀ i j, M i j = ∑ k, v i k * v j k) (hM_ne : M ≠ 0) {ε : ℝ} (hε₀ : 0 < ε) :
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ k, v i k
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix ι ι ℝ, IsCompletelyPos N ∧
      completelyPosRank N ≤ Fintype.card ι * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ ∧
      ∀ i j, |M i j - N i j| < ε := by
  classical
  intro ℓ L
  have hex_pos : ∃ (i₀ : ι) (k₀ : Fin d), 0 < v i₀ k₀ := by
    by_contra! hall
    have hv0 : ∀ i k, v i k = 0 := fun i k ↦ le_antisymm (hall i k) (hv i k)
    exact hM_ne (Matrix.ext fun i j ↦ by simp [hM i j, hv0])
  obtain ⟨i₀, k₀, hvi₀⟩ := hex_pos
  have hℓ_le : ∀ i : ι, ∑ k, v i k ≤ ℓ := fun i ↦
    Finset.le_sup' (fun t ↦ ∑ k, v t k) (Finset.mem_univ i)
  have hL_le : ∀ i : ι, ∑ k, v i k * v i k ≤ L := fun i ↦ by
    rw [← hM i i]; exact Finset.le_sup' (fun t ↦ M t t) (Finset.mem_univ i)
  have hℓ_pos : 0 < ℓ :=
    (hvi₀.trans_le (Finset.single_le_sum (fun k _ ↦ hv i₀ k) (Finset.mem_univ k₀))).trans_le
      (hℓ_le i₀)
  have hL_pos : 0 < L :=
    ((mul_pos hvi₀ hvi₀).trans_le
      (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v i₀ k)) (Finset.mem_univ k₀))).trans_le
      (hL_le i₀)
  let m : ℕ := ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  choose S hS_card hS_tail using fun i : ι ↦
    exists_finset_card_le_sum_compl_sq_le (hv i) (hℓ_le i) hm
  let v' (i : ι) (k : Fin d) : ℝ := if k ∈ S i then v i k else 0
  let N : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∑ k, v' i k * v' j k
  let U : Finset (Fin d) := Finset.univ.biUnion S
  let D : ℕ := Fintype.card ι * m
  have hD_pos : 1 ≤ D := Nat.mul_pos Fintype.card_pos hm
  have hU_card : U.card ≤ D := Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun i _ ↦ hS_card i).trans_eq (by simp [D])
  let eU : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let w (i : ι) (t : Fin D) : ℝ :=
    if ht : t.1 < U.card then v' i (eU.symm ⟨t.1, ht⟩).1 else 0
  have hw_nn : ∀ i t, 0 ≤ w i t := fun i t ↦ by dsimp only [w, v']; split_ifs <;> simp [hv]
  have hw_repr : ∀ i j, N i j = ∑ t : Fin D, w i t * w j t := fun i j ↦ by
    have hterm : ∀ t : Fin D, w i t * w j t =
        if ht : t.1 < U.card then v' i (eU.symm ⟨t.1, ht⟩).1 * v' j (eU.symm ⟨t.1, ht⟩).1 else 0 :=
      fun t ↦ by dsimp only [w]; split_ifs <;> simp
    simp_rw [hterm]
    rw [sum_fin_ite_lt_card_eq U hU_card eU fun k ↦ v' i k * v' j k]
    dsimp only [N, Matrix.of_apply]
    refine (Finset.sum_subset (Finset.subset_univ U) fun k _ hkU ↦ ?_).symm
    have hkSi : k ∉ S i := fun hk ↦ hkU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hk⟩)
    simp [v', hkSi]
  refine ⟨N, isCompletelyPos_iff.mpr ⟨D, hD_pos, w, hw_nn, hw_repr⟩,
    completelyPosRank_le_of_repr hD_pos hw_nn hw_repr, fun i j ↦ ?_⟩
  let x (t : ι) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (v t)
  let x' (t : ι) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (v' t)
  have hM_ip : M i j = inner ℝ (x i) (x j) := by
    rw [hM i j, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hN_ip : N i j = inner ℝ (x' i) (x' j) := by
    dsimp only [N, Matrix.of_apply]
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hx_norm : ∀ t : ι, ‖x t‖ ^ 2 ≤ (√L) ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt hL_pos.le]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le (hL_le t); simp [x, sq]
  have hx'_norm : ∀ t : ι, ‖x' t‖ ^ 2 ≤ (√L) ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt hL_pos.le]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hL_le t)
    dsimp only [x', v']; split_ifs <;> simp [sq, mul_self_nonneg]
  have hdiff_norm : ∀ t : ι, ‖x t - x' t‖ ^ 2 ≤ (ℓ / (2 * √(m : ℝ))) ^ 2 := fun t ↦ by
    have hδ_sq : (ℓ / (2 * √(m : ℝ))) ^ 2 = ℓ ^ 2 / (4 * (m : ℝ)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    rw [EuclideanSpace.norm_sq_eq, hδ_sq]
    have htail_eq : (∑ k : Fin d, ‖(x t - x' t).ofLp k‖ ^ 2) = ∑ k ∈ (S t)ᶜ, (v t k) ^ 2 := by
      rw [← sum_univ_ite_mem (S t)ᶜ]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ S t <;> simp [x, x', v', hk, sq]
    exact htail_eq ▸ hS_tail t
  rw [hM_ip, hN_ip]
  exact (abs_inner_sub_inner_le (Real.sqrt_nonneg L) (by positivity)
    (hx_norm j) (hx'_norm i) (hdiff_norm i) (hdiff_norm j)).trans_lt
    (two_mul_sqrt_mul_div_two_mul_sqrt_lt hL_pos hℓ_pos hε₀ (Nat.le_ceil _))

/-- **Approximate completely positive rank (diagonal positive-semidefinite Gram form)**: for
`M : Matrix (Fin n) (Fin n) ℝ` (`[NeZero n]`) with diagonal positive semidefinite Gram factors
`Matrix.diagonal (v i)` (`i : Fin n`), setting `ℓ = sup'_i (Matrix.diagonal (v i)).trace` and
`L = sup'_i M i i`, every `0 < ε < (1 / 2) * min (ℓ ^ 2) L` admits a completely positive matrix
`N : Matrix (Fin n) (Fin n) ℝ` with `completelyPosRank N ≤ n * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊` and
`|M i j - N i j| < ε` for all `i, j : Fin n`. -/
theorem exists_completelyPosRank_approx {n d : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin d → ℝ}
    (hA : ∀ i, (Matrix.diagonal (v i)).PosSemidef)
    (hM : ∀ i j, M i j = (Matrix.diagonal (v i) * Matrix.diagonal (v j)).trace)
    {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < (1 / 2 : ℝ) *
      min ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ (Matrix.diagonal (v i)).trace) ^ 2)
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i)) :
    let ℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (Matrix.diagonal (v i)).trace
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPos N ∧
      completelyPosRank N ≤ n * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ ∧
      ∀ i j, |M i j - N i j| < ε := by
  have hv : ∀ i k, 0 ≤ v i k := fun i ↦ Matrix.posSemidef_diagonal_iff.mp (hA i)
  have hM' : ∀ i j, M i j = ∑ k, v i k * v j k := fun i j ↦ by
    rw [hM i j, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hL_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i := by
    linarith [hε.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))]
  have hM_ne : M ≠ 0 := fun h0 ↦ by simp [h0] at hL_pos
  simpa only [Fintype.card_fin, Matrix.trace_diagonal] using
    exists_completelyPosRank_approx_of_pos hv hM' hM_ne hε₀

/-! ### 5. Orthogonal-projection Gram representations -/

/-- **Approximate cpsd-rank for orthogonal-projection Gram representations (finite-index form)**:
if `M : Matrix ι ι ℝ` (`[Fintype ι] [Nonempty ι]`) has a Gram representation by orthogonal
projections `P : ι → Matrix (Fin d) (Fin d) ℝ` (`(P i).PosSemidef` and `P i * P i = P i`), setting
`L = sup'_i M i i`, every `0 < ε < (1 / 2) * L ^ 2` admits a completely positive semidefinite
matrix `N : Matrix ι ι ℝ` with entrywise error `|M i j - N i j| < ε` and `cpsdRank` bounded by
`min (|ι| * ⌈9 * L ^ 3 / (2 * ε ^ 2)⌉₊)
  ((6 * L) ^ 4 * log (|ι| * ⌈18 * L ^ 3 / ε ^ 2⌉₊ + 1) / ε ^ 2)`. -/
theorem exists_cpsdRank_approx_of_proj_fintype {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℝ} {P : ι → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ i, (P i).PosSemidef) (hP_idem : ∀ i, P i * P i = P i)
    (hM : ∀ i j, M i j = (P i * P j).trace) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i) ^ 2) :
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix ι ι ℝ, IsCompletelyPosSemidef N ∧
      (cpsdRank N : ℝ) ≤ min
        ((Fintype.card ι : ℝ) * (⌈9 * L ^ 3 / (2 * ε ^ 2)⌉₊ : ℝ))
        ((6 * L) ^ 4 *
          Real.log ((Fintype.card ι : ℝ) * (⌈18 * L ^ 3 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2) ∧
      ∀ i j, |M i j - N i j| < ε := by
  have htr_eq : (fun i ↦ (P i).trace) = fun i ↦ M i i := funext fun i ↦ by rw [hM i i, hP_idem i]
  have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (P i).trace) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i := by rw [htr_eq]
  obtain ⟨N, hN_cpsd, hN_rank, hN_err⟩ :=
    exists_cpsdRank_approx_of_lt_half_sq hP hM hε₀ (by rwa [hsup_eq])
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
  exact ⟨N, hN_cpsd, by simpa only [hsup_eq, L, show 9 * L * L ^ 2 = 9 * L ^ 3 by ring,
    show 18 * L * L ^ 2 = 18 * L ^ 3 by ring] using hN_rank, hN_err⟩

/-- **Approximate cpsd-rank for orthogonal-projection Gram representations**: for
`M : Matrix (Fin n) (Fin n) ℝ` (`[NeZero n]`) with orthogonal-projection Gram factors
`P : Fin n → Matrix (Fin d) (Fin d) ℝ` (`(P i).PosSemidef` and `P i * P i = P i`), setting
`L = sup'_i M i i`, every `0 < ε < (1 / 2) * L ^ 2` admits a completely positive semidefinite
matrix `N : Matrix (Fin n) (Fin n) ℝ` with
`(cpsdRank N : ℝ) ≤ min (n * ⌈9 * L ^ 3 / (2 * ε ^ 2)⌉₊)
  ((6 * L) ^ 4 * log (n * ⌈18 * L ^ 3 / ε ^ 2⌉₊ + 1) / ε ^ 2)` and `|M i j - N i j| < ε` for all
`i, j : Fin n`. -/
theorem exists_cpsdRank_approx_of_proj {n d : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ i, (P i).PosSemidef) (hP_idem : ∀ i, P i * P i = P i)
    (hM : ∀ i j, M i j = (P i * P j).trace) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i) ^ 2) :
    let L : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i
    ∃ N : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPosSemidef N ∧
      (cpsdRank N : ℝ) ≤ min
        ((n : ℝ) * (⌈9 * L ^ 3 / (2 * ε ^ 2)⌉₊ : ℝ))
        ((6 * L) ^ 4 * Real.log ((n : ℝ) * (⌈18 * L ^ 3 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2) ∧
      ∀ i j, |M i j - N i j| < ε := by
  simpa only [Fintype.card_fin] using exists_cpsdRank_approx_of_proj_fintype hP hP_idem hM hε₀ hε

end MainTheorems

end Papers.arxiv_2012_06471
