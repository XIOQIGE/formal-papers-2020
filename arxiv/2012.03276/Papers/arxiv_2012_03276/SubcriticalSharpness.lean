module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Aoun, "Short proof of the sharpness
   of the phase transition for the random-cluster model with $q=2$", arXiv:2012.03276,
   https://arxiv.org/abs/2012.03276. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2012_03276.InfiniteVolume
public import «Papers».arxiv_2012_03276.SimonInequality

/-!
# Infinite-Volume Modified Simon's Inequality and Subcritical Exponential Decay

Infinite-volume limit of Lemma 1 (modified Simon's inequality for $q = 2$) and proof of
Theorem 1(2) (exponential decay of two-point connectivity for $p < \tilde{p}_c(2)$) from Yacine Aoun
(2020), *Short proof of the sharpness of the phase transition for the random-cluster model with
$q=2$* (`arXiv:2012.03276`):

- `modified_simons_inequality`: infinite-volume Lemma 1,
  $$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow z) \le
    p \sum_{(x, y) \in \Delta S} \mu_{S, p, 2}(0 \overset{S}{\leftrightarrow} x)\,
      \mu_{\mathbb{Z}^d, p, 2}(y \leftrightarrow z).$$
- `rcInfMeasure_real_conn_le_rcPhi_pow`: iterated boundary-step bound
  $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow z) \le
  \varphi_{p, 2}(S)^{\lfloor \|z\|_\infty / L \rfloor}$ whenever
  $0 \in S \subseteq \{u \in \mathbb{Z}^d : \|u\|_\infty < L\}$ ($L \ge 1$) and
  $\varphi_{p, 2}(S) \le 1$.
- `subcritical_exp_decay_intLInfNorm` and `subcritical_exp_decay`: Theorem 1(2), establishing
  $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow x) \le \exp(-c \|x\|_\infty)$ and
  $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow x) \le \exp(-c \|x\|_1)$ for all
  $p \in [0, \tilde{p}_c(2))$.

## Main declarations
- `Papers.«arxiv-2012.03276».modified_simons_inequality`.
- `Papers.«arxiv-2012.03276».rcInfMeasure_real_conn_le_rcPhi_pow`.
- `Papers.«arxiv-2012.03276».subcritical_exp_decay_intLInfNorm`,
  `Papers.«arxiv-2012.03276».subcritical_exp_decay`.

## Source correspondence
- `Short_proof_RCM.tex`, Section 1 (`Theorem 1(2)`, lines 51–55)
  and Section 2 (`Lemma 1`, lines 69–85).
-/

@[expose] public section

namespace Papers.arxiv_2012_03276

open Combinatorics.Grid Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### Infinite-volume modified Simon's inequality (Lemma 1) -/

section InfiniteVolumeSimon

/-- **Lemma 1 (Modified Simon's inequality, infinite-volume form)**: for any $d \in \mathbb{N}$,
finite subset $S \subseteq \mathbb{Z}^d$ with $0 \in S$, $z \notin S$, and $p \in [0, 1]$,
$$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow z) \le
  p \sum_{(x, y) \in \Delta S} \mu_{S, p, 2}(0 \overset{S}{\leftrightarrow} x)\,
    \mu_{\mathbb{Z}^d, p, 2}(y \leftrightarrow z).$$ -/
theorem modified_simons_inequality {d : ℕ} {S : Finset (Fin d → ℤ)}
    (h0S : (0 : Fin d → ℤ) ∈ S) {z : Fin d → ℤ} (hzS : z ∉ S)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (rcInfMeasure d p 2).real (rcInfConnEvent d 0 z) ≤
      p * ∑ e ∈ intLatticeOrientedBoundary d S,
        (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 e.1) *
          (rcInfMeasure d p 2).real (rcInfConnEvent d e.2 z) := by
  let R : ℕ := max (intLInfNorm z) (S.sup intLInfNorm)
  refine rcInfMeasure_real_conn_le_of_eventually_box d 0 z one_le_two hp ?_
  refine Filter.eventually_atTop.mpr ⟨R, fun m hm ↦ ?_⟩
  have hST : S ⊆ boxVertices d m := by
    intro u hu
    rw [mem_boxVertices]
    exact (Finset.le_sup (f := intLInfNorm) hu).trans ((le_max_right _ _).trans hm)
  have hzT : z ∈ boxVertices d m := by
    rw [mem_boxVertices]
    exact (le_max_left _ _).trans hm
  refine (modified_simons_inequality_finite hST h0S hzS hzT hp).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) hp.1
  exact mul_le_mul_of_nonneg_left
    (rcBoxMeasure_real_conn_le_rcInfMeasure d m e.2 z one_le_two hp) measureReal_nonneg

end InfiniteVolumeSimon

/-! ### Iterated boundary-step bound and subcritical exponential decay (Theorem 1(2)) -/

section SubcriticalDecay

private lemma intLInfNorm_boundary_out_le {d : ℕ} {S : Finset (Fin d → ℤ)} {L : ℕ}
    (hSL : ∀ u ∈ S, intLInfNorm u < L) {e : (Fin d → ℤ) × (Fin d → ℤ)}
    (he : e ∈ intLatticeOrientedBoundary d S) :
    intLInfNorm e.2 ≤ L := by
  obtain ⟨he1, _, hadj⟩ := mem_intLatticeOrientedBoundary.mp he
  have hstep : intLInfNorm e.2 ≤ intLInfNorm e.1 + 1 := by
    simpa [intLInfDist_zero_left] using
      intLInfDist_le_add_one_of_adj (0 : Fin d → ℤ) hadj.symm
  have he1_lt : intLInfNorm e.1 < L := hSL e.1 he1
  omega

/-- **Iterated boundary-step inequality**: if $0 \in S \subseteq \{u \in \mathbb{Z}^d :
\|u\|_\infty < L\}$ ($L \ge 1$) and $p \in [0, 1]$, then for every $z \in \mathbb{Z}^d$,
$$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow z) \le
  \varphi_{p, 2}(S)^{\lfloor \|z\|_\infty / L \rfloor}.$$ -/
theorem rcInfMeasure_real_conn_le_rcPhi_pow {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {S : Finset (Fin d → ℤ)} (h0S : (0 : Fin d → ℤ) ∈ S) {L : ℕ}
    (hSL : ∀ u ∈ S, intLInfNorm u < L) (z : Fin d → ℤ) :
    (rcInfMeasure d p 2).real (rcInfConnEvent d 0 z) ≤
      rcPhi d p 2 S ^ (intLInfNorm z / L) := by
  let _ : IsProbabilityMeasure (rcInfMeasure d p 2) :=
    isProbabilityMeasure_rcInfMeasure one_le_two hp
  have hL_pos : 0 < L := by
    have h0 := hSL 0 h0S
    simpa using h0
  suffices hgen : ∀ (k : ℕ) (w : Fin d → ℤ), k ≤ intLInfNorm w / L →
      (rcInfMeasure d p 2).real (rcInfConnEvent d 0 w) ≤ rcPhi d p 2 S ^ k from
    hgen (intLInfNorm z / L) z le_rfl
  intro k
  induction k with
  | zero =>
    intro w _
    rw [pow_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real_def])
  | succ k ih =>
    intro w hk
    have hw_ge : L ≤ intLInfNorm w := by
      by_contra! hlt
      rw [Nat.div_eq_of_lt hlt] at hk
      omega
    have hw_notS : w ∉ S := fun hwS ↦ (hSL w hwS).not_ge hw_ge
    refine (modified_simons_inequality h0S hw_notS hp).trans ?_
    have hterm : ∀ e ∈ intLatticeOrientedBoundary d S,
        (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 e.1) *
          (rcInfMeasure d p 2).real (rcInfConnEvent d e.2 w) ≤
        (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 e.1) *
          rcPhi d p 2 S ^ k := by
      intro e he
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have he2_le : intLInfNorm e.2 ≤ L := intLInfNorm_boundary_out_le hSL he
      have htri : intLInfNorm w ≤ intLInfNorm e.2 + intLInfNorm (w - e.2) := by
        have h1 := intLInfDist_triangle (0 : Fin d → ℤ) e.2 w
        simpa only [intLInfDist_def, zero_sub, intLInfNorm_neg, ← intLInfNorm_neg (e.2 - w),
          neg_sub] using h1
      have hsub_ge : intLInfNorm w - L ≤ intLInfNorm (w - e.2) := by omega
      have hdiv_ge : k ≤ intLInfNorm (w - e.2) / L := by
        have h1 : k ≤ (intLInfNorm w - L) / L := by
          have hadd : intLInfNorm w = intLInfNorm w - L + L := (Nat.sub_add_cancel hw_ge).symm
          rw [hadd, Nat.add_div_right _ hL_pos] at hk
          omega
        exact h1.trans (Nat.div_le_div_right hsub_ge)
      have htrans : (rcInfMeasure d p 2).real (rcInfConnEvent d e.2 w) =
          (rcInfMeasure d p 2).real (rcInfConnEvent d 0 (w - e.2)) := by
        have ht := rcInfMeasure_real_conn_translate d (-e.2) e.2 w one_le_two hp
        simpa [sub_eq_add_neg] using ht
      rw [htrans]
      exact ih (w - e.2) hdiv_ge
    calc p * ∑ e ∈ intLatticeOrientedBoundary d S,
          (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 e.1) *
            (rcInfMeasure d p 2).real (rcInfConnEvent d e.2 w)
      _ ≤ p * ∑ e ∈ intLatticeOrientedBoundary d S,
            (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 e.1) * rcPhi d p 2 S ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hp.1
      _ = rcPhi d p 2 S * rcPhi d p 2 S ^ k := by
          rw [← Finset.sum_mul, ← mul_assoc, rcPhi_def]
      _ = rcPhi d p 2 S ^ (k + 1) := by ring

private lemma weightedFKPartition_one_eq_one {V E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (p : ℝ) :
    weightedFKPartition ends 1 (fun _ ↦ p) = 1 := by
  rw [weightedFKPartition_def]
  simp_rw [weightedFKWeight_def, one_pow, mul_one]
  rw [← Fintype.prod_sum (fun (_ : E) (b : Bool) ↦ if b then p else 1 - p)]
  simp

private lemma weightedFKMeasure_one_real_allClosed {V E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (S : Finset E) :
    (weightedFKMeasure ends 1 (fun _ ↦ p)).real {ω : E → Bool | ∀ e ∈ S, ω e = false} =
      (1 - p) ^ S.card := by
  classical
  let B : Set (E → Bool) := {ω | ∀ e ∈ S, ω e = false}
  let res : (E → Bool) → ({e : E // e ∉ S} → Bool) := fun ω e ↦ ω e.1
  let extB : ({e : E // e ∉ S} → Bool) → (E → Bool) :=
    fun η e ↦ if h : e ∈ S then false else η ⟨e, h⟩
  have hext_mem : ∀ η, extB η ∈ B := fun η e he ↦ by simp [extB, he]
  have hext_res : ∀ η (e : {e : E // e ∉ S}), extB η e.1 = η e := fun η e ↦ by simp [extB, e.2]
  have hext_uniq : ∀ ω ∈ B, extB (res ω) = ω := fun ω hω ↦ funext fun e ↦ by
    by_cases h : e ∈ S <;> [simp [extB, h, hω e h]; simp [extB, res, h]]
  have hwt (η : {e : E // e ∉ S} → Bool) :
      weightedFKWeight ends 1 (fun _ ↦ p) (extB η) =
        (1 - p) ^ S.card *
          ∏ e : {e : E // e ∉ S}, if η e then p else 1 - p := by
    rw [weightedFKWeight_def, one_pow, mul_one,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he ↦ by simp [extB, he]
    · exact Finset.prod_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun e _ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
        (fun e he ↦ by simp [extB, (Finset.mem_filter.mp he).2])
  rw [weightedFKMeasure_real_apply ends zero_le_one (fun _ ↦ hp), weightedFKPartition_one_eq_one,
    div_one]
  have hsum_eq : (∑ ω : E → Bool, B.indicator (weightedFKWeight ends 1 (fun _ ↦ p)) ω) =
      ∑ ω ∈ Finset.univ.filter (· ∈ B), weightedFKWeight ends 1 (fun _ ↦ p) ω := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : ω ∈ B <;> simp [h]
  rw [hsum_eq]
  have hbij : ∑ ω ∈ Finset.univ.filter (· ∈ B), weightedFKWeight ends 1 (fun _ ↦ p) ω =
      ∑ η : {e : E // e ∉ S} → Bool, weightedFKWeight ends 1 (fun _ ↦ p) (extB η) :=
    (Finset.sum_bij (fun η _ ↦ extB η)
      (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_mem η⟩)
      (fun η₁ _ η₂ _ h ↦ funext fun e ↦ by rw [← hext_res η₁ e, ← hext_res η₂ e, h])
      (fun ω hω ↦ ⟨res ω, Finset.mem_univ _, hext_uniq ω (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  simp_rw [hwt]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : {e : E // e ∉ S}) (b : Bool) ↦
    if b then p else 1 - p)]
  simp

private lemma rcBoxMeasure_real_conn_le_one_sub_pow {d m : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) {x : Fin d → ℤ} (hx0 : x ≠ 0) :
    (rcBoxMeasure d m p 2).real (rcSetConnEvent d (boxVertices d m) 0 x) ≤
      1 - (1 - p) ^ (2 * d) := by
  classical
  let Λ := boxVertices d m
  let ends := latticeSubgraphEnds d Λ
  let U : Set (latticeSubgraphEdges d Λ → Bool) := rcSetConnEvent d Λ 0 x
  have hmU : MeasurableSet U :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d Λ)).symm ▸ trivial
  have hmono : Monotone (U.indicator (1 : (latticeSubgraphEdges d Λ → Bool) → ℝ)) :=
    fun ω₁ ω₂ hω ↦ by
      by_cases h1 : ω₁ ∈ U
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_mem (isUpperSet_rcSetConnEvent d Λ 0 x hω h1)]
        exact le_rfl
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hholley : (rcBoxMeasure d m p 2).real U ≤ (rcBoxMeasure d m p 1).real U := by
    have hint := holley_integral_weightedFKMeasure ends one_le_two zero_lt_one one_le_two
      (fun _ ↦ hp) (fun _ ↦ hp) (fun _ ↦ le_rfl) hmono
    rw [rcBoxMeasure_def, rcSetMeasure_def, rcBoxMeasure_def, rcSetMeasure_def]
    rwa [integral_indicator_one hmU, integral_indicator_one hmU] at hint
  let v₀ : Λ := ⟨0, zero_mem_boxVertices d m⟩
  let E₀ : Finset (latticeSubgraphEdges d Λ) :=
    Finset.univ.filter fun e ↦ v₀ ∈ e.1
  have hE₀_card : E₀.card ≤ 2 * d := by
    rw [← card_intLatticeNeighbors (0 : Fin d → ℤ)]
    let otherVert : latticeSubgraphEdges d Λ → Fin d → ℤ := fun e ↦
      Sym2.lift ⟨fun u v : Λ ↦ u.1 + v.1, fun u v ↦ add_comm u.1 v.1⟩ e.1
    have hother_prop : ∀ e ∈ E₀,
        otherVert e ∈ intLatticeNeighbors (0 : Fin d → ℤ) ∧
          ∃ hy : otherVert e ∈ Λ,
            e.1 = s(v₀, ⟨otherVert e, hy⟩) := by
      intro e he
      have hv₀ : v₀ ∈ e.1 := (Finset.mem_filter.mp he).2
      rcases e with ⟨e_sym, he_mem⟩
      induction e_sym using Sym2.ind with
      | _ a b =>
        rw [mem_latticeSubgraphEdges_mk] at he_mem
        simp only [Sym2.mem_iff] at hv₀
        rcases hv₀ with rfl | rfl
        · let e₁ : latticeSubgraphEdges d Λ :=
            ⟨s(v₀, b), (mem_latticeSubgraphEdges_mk v₀ b).mpr he_mem⟩
          have hval : otherVert e₁ = b.1 := by simp [otherVert, e₁, v₀]
          have hb_mem : otherVert e₁ ∈ Λ := by rw [hval]; exact b.2
          refine ⟨by rw [hval]; exact mem_intLatticeNeighbors.mpr he_mem, hb_mem, ?_⟩
          have hb_eq : b = (⟨otherVert e₁, hb_mem⟩ : Λ) := Subtype.ext hval.symm
          exact congrArg (Sym2.mk v₀) hb_eq
        · let e₁ : latticeSubgraphEdges d Λ :=
            ⟨s(a, v₀), (mem_latticeSubgraphEdges_mk a v₀).mpr he_mem⟩
          have hval : otherVert e₁ = a.1 := by simp [otherVert, e₁, v₀]
          have ha_mem : otherVert e₁ ∈ Λ := by rw [hval]; exact a.2
          refine ⟨by rw [hval]; exact mem_intLatticeNeighbors.mpr he_mem.symm, ha_mem, ?_⟩
          have ha_eq : a = (⟨otherVert e₁, ha_mem⟩ : Λ) := Subtype.ext hval.symm
          exact Sym2.eq_swap.trans (congrArg (Sym2.mk v₀) ha_eq)
    refine Finset.card_le_card_of_injOn otherVert (fun e he ↦ (hother_prop e he).1) ?_
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨_, hy₁, hs₁⟩ := hother_prop e₁ he₁
    obtain ⟨_, hy₂, hs₂⟩ := hother_prop e₂ he₂
    apply Subtype.ext
    rw [hs₁, hs₂]
    congr 1; exact Subtype.ext heq
  let C₀ : Set (latticeSubgraphEdges d Λ → Bool) := {ω | ∀ e ∈ E₀, ω e = false}
  have hmC₀ : MeasurableSet C₀ :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d Λ)).symm ▸ trivial
  have hdisj : Disjoint U C₀ := by
    refine Set.disjoint_left.mpr fun ω hU hC ↦ ?_
    obtain ⟨_, hxΛ, ⟨w⟩⟩ := hU
    cases w with
    | nil => exact hx0 rfl
    | @cons a b c hadj _ =>
      rcases hadj with ⟨_, e, he, hωe⟩
      rw [latticeSubgraphEnds_apply] at he
      have hv₀ : v₀ ∈ e.1 := by
        have hmem : (0 : Fin d → ℤ) ∈ Sym2.map Subtype.val e.1 := by
          rw [he]; exact Sym2.mem_mk_left _ _
        obtain ⟨u, hu, hu0⟩ := Sym2.mem_map.mp hmem
        have : u = v₀ := Subtype.ext hu0
        rwa [← this]
      have hfalse := hC e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hv₀⟩)
      rw [hfalse] at hωe
      cases hωe
  let _ : IsProbabilityMeasure (rcBoxMeasure d m p 1) :=
    isProbabilityMeasure_rcBoxMeasure zero_lt_one hp
  have hU_le_compl : (rcBoxMeasure d m p 1).real U ≤ 1 - (rcBoxMeasure d m p 1).real C₀ := by
    rw [← probReal_compl_eq_one_sub hmC₀]
    exact measureReal_mono hdisj.subset_compl_right
  have hC₀_eq : (rcBoxMeasure d m p 1).real C₀ = (1 - p) ^ E₀.card := by
    rw [rcBoxMeasure_def, rcSetMeasure_def]
    exact weightedFKMeasure_one_real_allClosed ends hp E₀
  have hpow_le : (1 - p) ^ (2 * d) ≤ (1 - p) ^ E₀.card :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hp.2) (sub_le_self 1 hp.1) hE₀_card
  linarith

private lemma rcInfMeasure_real_conn_le_one_sub_pow {d : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) {x : Fin d → ℤ} (hx0 : x ≠ 0) :
    (rcInfMeasure d p 2).real (rcInfConnEvent d 0 x) ≤ 1 - (1 - p) ^ (2 * d) := by
  refine rcInfMeasure_real_conn_le_of_eventually_box d 0 x one_le_two hp ?_
  refine Filter.eventually_atTop.mpr ⟨intLInfNorm x, fun _ _ ↦ ?_⟩
  exact rcBoxMeasure_real_conn_le_one_sub_pow hp hx0

/-- **Theorem 1(2) ($\ell_\infty$-norm form)**: for every $d \in \mathbb{N}$ and every
$p \in [0, \tilde{p}_c(2))$, there exists $c = c(p) > 0$ such that for all $x \in \mathbb{Z}^d$,
$$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow x) \le \exp(-c \|x\|_\infty).$$ -/
theorem subcritical_exp_decay_intLInfNorm {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hlt : p < rcTildeCritProb d 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℤ,
      (rcInfMeasure d p 2).real (rcInfConnEvent d 0 x) ≤
        Real.exp (-c * (intLInfNorm x : ℝ)) := by
  have hp1 : p < 1 := hlt.trans_le (rcTildeCritProb_mem_Icc d 2).2
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0, hp1.le⟩
  let _ : IsProbabilityMeasure (rcInfMeasure d p 2) :=
    isProbabilityMeasure_rcInfMeasure one_le_two hp
  obtain ⟨S, h0S, hphi_lt⟩ := exists_rcPhi_lt_one_of_lt_rcTildeCritProb one_le_two hp0 hlt
  let L : ℕ := S.sup intLInfNorm + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hSL : ∀ u ∈ S, intLInfNorm u < L := fun u hu ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := intLInfNorm) hu)
  let q₀ : ℝ := 1 - (1 - p) ^ (2 * d)
  have hq₀_lt : q₀ < 1 := by
    dsimp only [q₀]
    linarith [pow_pos (sub_pos.mpr hp1) (2 * d)]
  let β : ℝ := max (max (rcPhi d p 2 S) q₀) (1 / 2)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ_lt : β < 1 := max_lt (max_lt hphi_lt hq₀_lt) (by norm_num)
  have hlog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt)
  let c : ℝ := (-Real.log β) / (2 * (L : ℝ))
  have hc_pos : 0 < c := by
    have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    positivity
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp only [intLInfNorm_zero, CharP.cast_eq_zero, mul_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real_def])
  · by_cases hxL : intLInfNorm x < L
    · have hconn_le : (rcInfMeasure d p 2).real (rcInfConnEvent d 0 x) ≤ β :=
        (rcInfMeasure_real_conn_le_one_sub_pow hp hx0).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      have hβ_eq : β = Real.exp (-(-Real.log β)) := by
        rw [neg_neg, Real.exp_log hβ_pos]
      have hx_le : (intLInfNorm x : ℝ) ≤ (L : ℝ) := by exact_mod_cast hxL.le
      have hexp_le : -(-Real.log β) ≤ -c * (intLInfNorm x : ℝ) := by
        have h1 : c * (intLInfNorm x : ℝ) ≤ c * (L : ℝ) := mul_le_mul_of_nonneg_left hx_le hc_pos.le
        have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
        have h2 : c * (L : ℝ) = (-Real.log β) / 2 := by
          dsimp only [c]; field_simp [hL_ne]
        linarith
      exact hconn_le.trans (hβ_eq ▸ Real.exp_le_exp.mpr hexp_le)
    · push Not at hxL
      have hpow_le : (rcInfMeasure d p 2).real (rcInfConnEvent d 0 x) ≤
          β ^ (intLInfNorm x / L) :=
        (rcInfMeasure_real_conn_le_rcPhi_pow hp h0S hSL x).trans
          (pow_le_pow_left₀ (rcPhi_nonneg hp0 2 S)
            ((le_max_left _ _).trans (le_max_left _ _)) _)
      have hpow_eq : β ^ (intLInfNorm x / L) =
          Real.exp (-((-Real.log β) * ((intLInfNorm x / L : ℕ) : ℝ))) := by
        conv_lhs => rw [← Real.exp_log hβ_pos]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      have hdiv_bound : (intLInfNorm x : ℝ) ≤ 2 * (L : ℝ) * ((intLInfNorm x / L : ℕ) : ℝ) := by
        have h1 : intLInfNorm x < L * (intLInfNorm x / L) + L := by
          have hmod := Nat.div_add_mod (intLInfNorm x) L
          have hmod_lt := Nat.mod_lt (intLInfNorm x) hL_pos
          omega
        have h2 : 1 ≤ intLInfNorm x / L := (Nat.le_div_iff_mul_le hL_pos).mpr (by simpa using hxL)
        have h3 : intLInfNorm x ≤ 2 * L * (intLInfNorm x / L) := by
          have hmul_ge : L ≤ L * (intLInfNorm x / L) := Nat.le_mul_of_pos_right L h2
          have h2L : 2 * L * (intLInfNorm x / L) =
              L * (intLInfNorm x / L) + L * (intLInfNorm x / L) := by ring
          omega
        exact_mod_cast h3
      have hexp_le : -((-Real.log β) * ((intLInfNorm x / L : ℕ) : ℝ)) ≤
          -c * (intLInfNorm x : ℝ) := by
        dsimp only [c]
        have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
        have h1 := mul_le_mul_of_nonneg_left hdiv_bound hc_pos.le
        have h2 : (-Real.log β) / (2 * (L : ℝ)) * (2 * (L : ℝ) * ((intLInfNorm x / L : ℕ) : ℝ)) =
            (-Real.log β) * ((intLInfNorm x / L : ℕ) : ℝ) := by
          field_simp [hL_ne]
        linarith
      exact hpow_le.trans (hpow_eq ▸ Real.exp_le_exp.mpr hexp_le)

/-- **Theorem 1(2) ($\ell_1$-norm form)**: for every $d \in \mathbb{N}$ and every
$p \in [0, \tilde{p}_c(2))$, there exists $c = c(p) > 0$ such that for all $x \in \mathbb{Z}^d$,
$$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow x) \le \exp(-c \|x\|_1).$$ -/
theorem subcritical_exp_decay {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hlt : p < rcTildeCritProb d 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℤ,
      (rcInfMeasure d p 2).real (rcInfConnEvent d 0 x) ≤
        Real.exp (-c * (intL1Norm x : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hbound⟩ := subcritical_exp_decay_intLInfNorm hp0 hlt
  let D : ℕ := max d 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨c₀ / (D : ℝ), div_pos hc₀_pos hD_pos, fun x ↦ (hbound x).trans (Real.exp_le_exp.mpr ?_)⟩
  have hnorm : (intL1Norm x : ℝ) ≤ (D : ℝ) * (intLInfNorm x : ℝ) := by
    have h1 : intL1Norm x ≤ D * intLInfNorm x :=
      (intL1Norm_le_mul_intLInfNorm x).trans (Nat.mul_le_mul_right _ (le_max_left d 1))
    exact_mod_cast h1
  have hmul := mul_le_mul_of_nonneg_left hnorm (div_pos hc₀_pos hD_pos).le
  have hdiv : c₀ / (D : ℝ) * ((D : ℝ) * (intLInfNorm x : ℝ)) = c₀ * (intLInfNorm x : ℝ) := by
    field_simp [hD_pos.ne']
  linarith

end SubcriticalDecay

end Papers.arxiv_2012_03276
