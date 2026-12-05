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

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.Sharpness
public import PaperLib.Probability.StatisticalMechanics.SupercriticalFK
public import PaperLib.Probability.StatisticalMechanics.WeightedFK

/-!
# Finite-Volume Random-Cluster Measures, $\varphi_p(S)$, and $\tilde{p}_c$ on $\mathbb{Z}^d$

Core definitions and finite-volume properties for Yacine Aoun (2020), *Short proof of the sharpness
of the phase transition for the random-cluster model with $q=2$* (`arXiv:2012.03276`):

- $\ell_\infty$ boxes `boxVertices d n` ($\Lambda_n$) and inner boundaries `boxInnerBoundary d n`
  ($\partial \Lambda_n$) in $\mathbb{Z}^d = \mathrm{Fin}\,d \to \mathbb{Z}$.
- Finite-volume free-boundary random-cluster measures `rcSetMeasure d S p q` ($\mu_{S, p, q}$) and
  `rcBoxMeasure d n p q` ($\mu_{\Lambda_n, p, q}$) via `ProbabilityTheory.weightedFKMeasure` on
  `ProbabilityTheory.latticeSubgraphEnds`.
- Open-cluster connectivity events `rcSetConnEvent d S x y` ($x \overset{S}{\leftrightarrow} y$) and
  `rcBoxBoundaryConnEvent d n` ($0 \overset{\Lambda_n}{\leftrightarrow} \partial \Lambda_n$).
- The Duminil-Copin–Tassion functional `rcPhi d p q S` ($\varphi_{p, q}(S)$) over the oriented edge
  boundary `SimpleGraph.intLatticeOrientedBoundary d S` ($\Delta S$), and the alternative critical
  parameter `rcTildeCritProb d q` ($\tilde{p}_c(q)$).

## Main declarations
- `Papers.«arxiv-2012.03276».boxVertices`, `Papers.«arxiv-2012.03276».boxInnerBoundary`.
- `Papers.«arxiv-2012.03276».rcSetMeasure`, `Papers.«arxiv-2012.03276».rcBoxMeasure`.
- `Papers.«arxiv-2012.03276».rcSetConnEvent`, `Papers.«arxiv-2012.03276».rcBoxBoundaryConnEvent`.
- `Papers.«arxiv-2012.03276».rcPhi`, `Papers.«arxiv-2012.03276».rcTildeCritProb`,
  `Papers.«arxiv-2012.03276».rcTildeCritProb_mem_Icc`,
  `Papers.«arxiv-2012.03276».rcTildeCritProb_pos`,
  `Papers.«arxiv-2012.03276».rcPhi_ge_one_of_gt_rcTildeCritProb`,
  `Papers.«arxiv-2012.03276».exists_rcPhi_lt_one_of_lt_rcTildeCritProb`.

## Source correspondence
- `Short_proof_RCM.tex`, Section 1 (`Introduction`, lines 18–45):
  definitions of $\mu_{\Lambda, p, q}$, $x \overset{S}{\leftrightarrow} y$, $\varphi_p(S)$,
  and $\tilde{p}_c$.
-/

@[expose] public section

namespace Papers.arxiv_2012_03276

open Combinatorics.Grid Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### Boxes, boundaries, and finite-volume random-cluster measures -/

section FiniteVolume

/-- Closed $\ell_\infty$ box $\Lambda_n = B^\infty_n(0) \subseteq \mathbb{Z}^d$. -/
def boxVertices (d n : ℕ) : Finset (Fin d → ℤ) :=
  intLInfBall (0 : Fin d → ℤ) n

/-- Definitional unfolding of `boxVertices`. -/
theorem boxVertices_def (d n : ℕ) : boxVertices d n = intLInfBall (0 : Fin d → ℤ) n := rfl

@[simp, grind =]
theorem mem_boxVertices {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ boxVertices d n ↔ intLInfNorm x ≤ n := by
  simp [boxVertices_def, mem_intLInfBall, intLInfDist_zero_left]

theorem zero_mem_boxVertices (d n : ℕ) : (0 : Fin d → ℤ) ∈ boxVertices d n := by
  simp [boxVertices_def]

/-- Inner boundary $\partial \Lambda_n = S^\infty_n(0) \subseteq \Lambda_n$. -/
def boxInnerBoundary (d n : ℕ) : Finset (Fin d → ℤ) :=
  intLInfSphere (0 : Fin d → ℤ) n

/-- Definitional unfolding of `boxInnerBoundary`. -/
theorem boxInnerBoundary_def (d n : ℕ) :
    boxInnerBoundary d n = intLInfSphere (0 : Fin d → ℤ) n := rfl

@[simp, grind =]
theorem mem_boxInnerBoundary {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ boxInnerBoundary d n ↔ intLInfNorm x = n := by
  simp [boxInnerBoundary_def, mem_intLInfSphere, intLInfDist_zero_left]

/-- Every vertex in `boxInnerBoundary d n` belongs to `boxVertices d n`. -/
theorem boxInnerBoundary_subset_boxVertices (d n : ℕ) :
    boxInnerBoundary d n ⊆ boxVertices d n := by
  intro x hx
  simp only [mem_boxInnerBoundary] at hx
  simp [hx]

/-- When $1 \le n$, the origin $0 \in \mathbb{Z}^d$ does not lie on $\partial \Lambda_n$. -/
theorem zero_notMem_boxInnerBoundary {d n : ℕ} (hn : 1 ≤ n) :
    (0 : Fin d → ℤ) ∉ boxInnerBoundary d n := by
  simp only [mem_boxInnerBoundary, intLInfNorm_zero]; omega

/-- Finite-volume random-cluster measure $\mu_{S, p, q}$ with free boundary conditions on the
nearest-neighbor subgraph induced by $S \subseteq \mathbb{Z}^d$. -/
noncomputable def rcSetMeasure (d : ℕ) (S : Finset (Fin d → ℤ)) (p q : ℝ) :
    Measure (latticeSubgraphEdges d S → Bool) :=
  weightedFKMeasure (latticeSubgraphEnds d S) q (fun _ ↦ p)

/-- Definitional unfolding of `rcSetMeasure`. -/
theorem rcSetMeasure_def (d : ℕ) (S : Finset (Fin d → ℤ)) (p q : ℝ) :
    rcSetMeasure d S p q = weightedFKMeasure (latticeSubgraphEnds d S) q (fun _ ↦ p) := rfl

/-- For $q > 0$ and $p \in [0, 1]$, `rcSetMeasure d S p q` is a probability measure. -/
theorem isProbabilityMeasure_rcSetMeasure {d : ℕ} (S : Finset (Fin d → ℤ)) {p q : ℝ}
    (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (rcSetMeasure d S p q) :=
  isProbabilityMeasure_weightedFKMeasure _ hq fun _ ↦ hp

/-- Finite-volume random-cluster measure $\mu_{\Lambda_n, p, q}$ on the box $\Lambda_n$ with free
boundary conditions. -/
noncomputable def rcBoxMeasure (d n : ℕ) (p q : ℝ) :
    Measure (latticeSubgraphEdges d (boxVertices d n) → Bool) :=
  rcSetMeasure d (boxVertices d n) p q

/-- Definitional unfolding of `rcBoxMeasure`. -/
theorem rcBoxMeasure_def (d n : ℕ) (p q : ℝ) :
    rcBoxMeasure d n p q = rcSetMeasure d (boxVertices d n) p q := rfl

/-- For $q > 0$ and $p \in [0, 1]$, `rcBoxMeasure d n p q` is a probability measure. -/
theorem isProbabilityMeasure_rcBoxMeasure {d n : ℕ} {p q : ℝ}
    (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (rcBoxMeasure d n p q) :=
  isProbabilityMeasure_rcSetMeasure _ hq hp

/-- Finite-volume open-cluster connection event $\{x \overset{S}{\leftrightarrow} y\}$ on
configurations in $S$. -/
def rcSetConnEvent (d : ℕ) (S : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) :
    Set (latticeSubgraphEdges d S → Bool) :=
  {ω | ∃ (hx : x ∈ S) (hy : y ∈ S),
    (multiOpenGraph (latticeSubgraphEnds d S) ω).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- Definitional unfolding of `rcSetConnEvent`. -/
theorem rcSetConnEvent_def (d : ℕ) (S : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) :
    rcSetConnEvent d S x y =
      {ω | ∃ (hx : x ∈ S) (hy : y ∈ S),
        (multiOpenGraph (latticeSubgraphEnds d S) ω).Reachable ⟨x, hx⟩ ⟨y, hy⟩} := rfl

@[simp, grind =]
theorem mem_rcSetConnEvent {d : ℕ} {S : Finset (Fin d → ℤ)} {x y : Fin d → ℤ}
    {ω : latticeSubgraphEdges d S → Bool} :
    ω ∈ rcSetConnEvent d S x y ↔
      ∃ (hx : x ∈ S) (hy : y ∈ S),
        (multiOpenGraph (latticeSubgraphEnds d S) ω).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

/-- `rcSetConnEvent d S x y` is an increasing (upper-set) event. -/
theorem isUpperSet_rcSetConnEvent (d : ℕ) (S : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) :
    IsUpperSet (rcSetConnEvent d S x y) := by
  rintro ω₁ ω₂ hle ⟨hx, hy, hr⟩
  exact ⟨hx, hy, hr.mono (multiOpenGraph_mono (latticeSubgraphEnds d S) hle)⟩

/-- When $x \in S$, `{x ↔ x}` in $S$ has probability $1$ for $q > 0, p \in [0, 1]$. -/
theorem rcSetMeasure_real_rcSetConnEvent_self {d : ℕ} {S : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (hx : x ∈ S) {p q : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) :
    (rcSetMeasure d S p q).real (rcSetConnEvent d S x x) = 1 := by
  let _ : IsProbabilityMeasure (rcSetMeasure d S p q) := isProbabilityMeasure_rcSetMeasure S hq hp
  have huniv : rcSetConnEvent d S x x = Set.univ := by
    ext ω; simp only [mem_rcSetConnEvent, Set.mem_univ, iff_true]
    exact ⟨hx, hx, Reachable.refl _⟩
  rw [huniv, probReal_univ]

/-- Finite-volume box-boundary connection event $\{0 \overset{\Lambda_n}{\leftrightarrow}
\partial \Lambda_n\}$. -/
def rcBoxBoundaryConnEvent (d n : ℕ) :
    Set (latticeSubgraphEdges d (boxVertices d n) → Bool) :=
  {ω | latticeSetsConnected ω {(0 : Fin d → ℤ)} (boxInnerBoundary d n : Set (Fin d → ℤ))}

/-- Definitional unfolding of `rcBoxBoundaryConnEvent`. -/
theorem rcBoxBoundaryConnEvent_def (d n : ℕ) :
    rcBoxBoundaryConnEvent d n =
      {ω | latticeSetsConnected ω {(0 : Fin d → ℤ)}
        (boxInnerBoundary d n : Set (Fin d → ℤ))} := rfl

@[simp, grind =]
theorem mem_rcBoxBoundaryConnEvent {d n : ℕ}
    {ω : latticeSubgraphEdges d (boxVertices d n) → Bool} :
    ω ∈ rcBoxBoundaryConnEvent d n ↔
      ∃ (y : Fin d → ℤ) (hy : y ∈ boxInnerBoundary d n),
        (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω).Reachable
          ⟨0, zero_mem_boxVertices d n⟩ ⟨y, boxInnerBoundary_subset_boxVertices d n hy⟩ := by
  simp only [rcBoxBoundaryConnEvent_def, Set.mem_ofPred_eq, latticeSetsConnected_iff,
    Set.mem_singleton_iff, Finset.mem_coe]
  constructor
  · rintro ⟨u, v, hu0, hv, hr⟩
    have hu : u = ⟨0, zero_mem_boxVertices d n⟩ := Subtype.ext hu0
    exact ⟨v.1, hv, hu ▸ hr⟩
  · rintro ⟨y, hy, hr⟩
    exact ⟨⟨0, zero_mem_boxVertices d n⟩, ⟨y, boxInnerBoundary_subset_boxVertices d n hy⟩,
      rfl, hy, hr⟩

/-- `rcBoxBoundaryConnEvent d n` is an increasing (upper-set) event. -/
theorem isUpperSet_rcBoxBoundaryConnEvent (d n : ℕ) :
    IsUpperSet (rcBoxBoundaryConnEvent d n) :=
  latticeSetsConnected_mono _ _

end FiniteVolume

/-! ### The Duminil-Copin–Tassion functional $\varphi_{p, q}(S)$ and $\tilde{p}_c(q)$ -/

section PhiAndTildeCrit

/-- The Duminil-Copin–Tassion boundary-sum functional
$\varphi_{p, q}(S) = p \sum_{(x, y) \in \Delta S} \mu_{S, p, q}(0 \overset{S}{\leftrightarrow} x)$
for a finite set $S \subseteq \mathbb{Z}^d$. -/
noncomputable def rcPhi (d : ℕ) (p q : ℝ) (S : Finset (Fin d → ℤ)) : ℝ :=
  p * ∑ e ∈ intLatticeOrientedBoundary d S,
    (rcSetMeasure d S p q).real (rcSetConnEvent d S 0 e.1)

/-- Definitional unfolding of `rcPhi`. -/
theorem rcPhi_def (d : ℕ) (p q : ℝ) (S : Finset (Fin d → ℤ)) :
    rcPhi d p q S = p * ∑ e ∈ intLatticeOrientedBoundary d S,
      (rcSetMeasure d S p q).real (rcSetConnEvent d S 0 e.1) := rfl

/-- `rcPhi d p q S` is nonnegative whenever $0 \le p$. -/
theorem rcPhi_nonneg {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (q : ℝ) (S : Finset (Fin d → ℤ)) :
    0 ≤ rcPhi d p q S :=
  mul_nonneg hp (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- At $p = 0$, `rcPhi d 0 q S = 0`. -/
@[simp]
theorem rcPhi_zero (d : ℕ) (q : ℝ) (S : Finset (Fin d → ℤ)) : rcPhi d 0 q S = 0 := by
  simp [rcPhi_def]

/-- Monotonicity of `rcPhi d · q S` in $p \in [0, 1]$ for $1 \le q$. -/
theorem rcPhi_mono {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (S : Finset (Fin d → ℤ))
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) (hle : p₁ ≤ p₂) :
    rcPhi d p₁ q S ≤ rcPhi d p₂ q S := by
  rw [rcPhi_def, rcPhi_def]
  refine mul_le_mul hle (Finset.sum_le_sum fun e _ ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hp₂.1
  let U : Set (latticeSubgraphEdges d S → Bool) := rcSetConnEvent d S 0 e.1
  have hU : IsUpperSet U := isUpperSet_rcSetConnEvent d S 0 e.1
  have hmU : MeasurableSet U :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d S)).symm ▸ trivial
  have hmono : Monotone (U.indicator (1 : (latticeSubgraphEdges d S → Bool) → ℝ)) :=
    fun ω₁ ω₂ hω ↦ by
      by_cases h1 : ω₁ ∈ U
      · simp [h1, hU hω h1]
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hint := holley_integral_weightedFKMeasure (latticeSubgraphEnds d S) hq
    (zero_lt_one.trans_le hq) le_rfl (fun _ ↦ hp₁) (fun _ ↦ hp₂) (fun _ ↦ hle) hmono
  rwa [integral_indicator_one hmU, integral_indicator_one hmU] at hint

/-- Exact evaluation on the singleton $\{0\}$: $\varphi_{p, q}(\{0\}) = 2 d p$ for $q > 0,
p \in [0, 1]$. -/
theorem rcPhi_singleton_zero {d : ℕ} {p q : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) :
    rcPhi d p q {0} = 2 * (d : ℝ) * p := by
  rw [rcPhi_def]
  have hsum : ∑ e ∈ intLatticeOrientedBoundary d {0},
      (rcSetMeasure d {0} p q).real (rcSetConnEvent d {0} 0 e.1) = 2 * (d : ℝ) := by
    have hterm : ∀ e ∈ intLatticeOrientedBoundary d {0},
        (rcSetMeasure d {0} p q).real (rcSetConnEvent d {0} 0 e.1) = 1 := fun e he ↦ by
      have he1 : e.1 = 0 := Finset.mem_singleton.mp (mem_intLatticeOrientedBoundary.mp he).1
      rw [he1]
      exact rcSetMeasure_real_rcSetConnEvent_self (Finset.mem_singleton_self 0) hq hp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (intLatticeOrientedBoundary d {0}).card = 2 * d := by
      let emb : (Fin d → ℤ) ↪ (Fin d → ℤ) × (Fin d → ℤ) :=
        ⟨fun y ↦ (0, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have heq : intLatticeOrientedBoundary d {0} =
          (intLatticeNeighbors (0 : Fin d → ℤ)).map emb := by
        ext ⟨x, y⟩
        simp only [mem_intLatticeOrientedBoundary, Finset.mem_singleton, Finset.mem_map, emb,
          mem_intLatticeNeighbors]
        constructor
        · rintro ⟨rfl, _, hadj⟩
          exact ⟨y, hadj, rfl⟩
        · rintro ⟨y', hadj, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨rfl, fun hy0 ↦ (intLatticeGraph d).ne_of_adj hadj hy0.symm, hadj⟩
      rw [heq, Finset.card_map, card_intLatticeNeighbors]
    exact_mod_cast hcard
  rw [hsum]; ring

/-- The Duminil-Copin–Tassion alternative critical parameter
$\tilde{p}_c(q) = \sup\{p \in [0, 1] : \exists S \text{ finite}, 0 \in S \wedge
\varphi_{p, q}(S) < 1\}$. -/
noncomputable def rcTildeCritProb (d : ℕ) (q : ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∃ S : Finset (Fin d → ℤ),
    (0 : Fin d → ℤ) ∈ S ∧ rcPhi d p q S < 1}

/-- Definitional unfolding of `rcTildeCritProb`. -/
theorem rcTildeCritProb_def (d : ℕ) (q : ℝ) :
    rcTildeCritProb d q = sSup {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∃ S : Finset (Fin d → ℤ),
      (0 : Fin d → ℤ) ∈ S ∧ rcPhi d p q S < 1} := rfl

private lemma zero_mem_rcTildeCritSet (d : ℕ) (q : ℝ) :
    (0 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∃ S : Finset (Fin d → ℤ),
      (0 : Fin d → ℤ) ∈ S ∧ rcPhi d p q S < 1} :=
  ⟨⟨le_rfl, zero_le_one⟩, {0}, Finset.mem_singleton_self 0, by simp⟩

private lemma bddAbove_rcTildeCritSet (d : ℕ) (q : ℝ) :
    BddAbove {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∃ S : Finset (Fin d → ℤ),
      (0 : Fin d → ℤ) ∈ S ∧ rcPhi d p q S < 1} :=
  ⟨1, fun _ hp ↦ hp.1.2⟩

/-- `rcTildeCritProb d q` always lies in $[0, 1]$. -/
theorem rcTildeCritProb_mem_Icc (d : ℕ) (q : ℝ) : rcTildeCritProb d q ∈ Set.Icc 0 1 := by
  rw [rcTildeCritProb_def]
  exact ⟨le_csSup (bddAbove_rcTildeCritSet d q) (zero_mem_rcTildeCritSet d q),
    csSup_le ⟨0, zero_mem_rcTildeCritSet d q⟩ fun _ hp ↦ hp.1.2⟩

/-- For every $d \in \mathbb{N}$ and $q > 0$, $\tilde{p}_c(q) > 0$. -/
theorem rcTildeCritProb_pos (d : ℕ) {q : ℝ} (hq : 0 < q) : 0 < rcTildeCritProb d q := by
  by_cases hd : d = 0
  · subst hd
    have hmem : (1 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∃ S : Finset (Fin 0 → ℤ),
        (0 : Fin 0 → ℤ) ∈ S ∧ rcPhi 0 p q S < 1} :=
      ⟨⟨zero_le_one, le_rfl⟩, {0}, Finset.mem_singleton_self 0, by
        rw [rcPhi_singleton_zero hq ⟨zero_le_one, le_rfl⟩]; norm_num⟩
    have hle := le_csSup (bddAbove_rcTildeCritSet 0 q) hmem
    rw [← rcTildeCritProb_def] at hle
    linarith
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let p₀ : ℝ := 1 / (4 * (d : ℝ))
    have hp₀_pos : 0 < p₀ := by positivity
    have hp₀_le : p₀ ≤ 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      dsimp only [p₀]; rw [div_le_one (by linarith)]; linarith
    have hphi : rcPhi d p₀ q {0} < 1 := by
      rw [rcPhi_singleton_zero hq ⟨hp₀_pos.le, hp₀_le⟩]
      dsimp only [p₀]
      have hmul : 2 * (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 2 := by
        field_simp [hd_pos.ne']; ring
      linarith
    have hmem : p₀ ∈ {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∃ S : Finset (Fin d → ℤ),
        (0 : Fin d → ℤ) ∈ S ∧ rcPhi d p q S < 1} :=
      ⟨⟨hp₀_pos.le, hp₀_le⟩, {0}, Finset.mem_singleton_self 0, hphi⟩
    exact hp₀_pos.trans_le (le_csSup (bddAbove_rcTildeCritSet d q) hmem)

/-- Above $\tilde{p}_c(q)$, every finite set $S \ni 0$ satisfies $\varphi_{p, q}(S) \ge 1$. -/
theorem rcPhi_ge_one_of_gt_rcTildeCritProb {d : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hgt : rcTildeCritProb d q < p)
    {S : Finset (Fin d → ℤ)} (h0S : (0 : Fin d → ℤ) ∈ S) :
    1 ≤ rcPhi d p q S := by
  by_contra! hlt
  have hmem : p ∈ {r : ℝ | r ∈ Set.Icc 0 1 ∧ ∃ T : Finset (Fin d → ℤ),
      (0 : Fin d → ℤ) ∈ T ∧ rcPhi d r q T < 1} := ⟨hp, S, h0S, hlt⟩
  exact hgt.not_ge (le_csSup (bddAbove_rcTildeCritSet d q) hmem)

/-- Below $\tilde{p}_c(q)$ (for $1 \le q$), there exists a finite set $S \ni 0$ with
$\varphi_{p, q}(S) < 1$. -/
theorem exists_rcPhi_lt_one_of_lt_rcTildeCritProb {d : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hp0 : 0 ≤ p) (hlt : p < rcTildeCritProb d q) :
    ∃ S : Finset (Fin d → ℤ), (0 : Fin d → ℤ) ∈ S ∧ rcPhi d p q S < 1 := by
  rw [rcTildeCritProb_def] at hlt
  obtain ⟨r, ⟨hr, S, h0S, hrphi⟩, hpr⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero_mem_rcTildeCritSet d q⟩ hlt
  have hp1 : p ≤ 1 := hpr.le.trans hr.2
  exact ⟨S, h0S, (rcPhi_mono hq S ⟨hp0, hp1⟩ hr hpr.le).trans_lt hrphi⟩

end PhiAndTildeCrit

end Papers.arxiv_2012_03276
