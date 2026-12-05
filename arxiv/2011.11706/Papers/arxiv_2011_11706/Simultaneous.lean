module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.arxiv_2011_11706.Streaming

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simultaneous Vertex-Partition Communication Protocol for Planar Matching Size

This module formalizes Section 3.2 and the simultaneous communication protocol theorem of
Hossein Jowhari, *An Estimator for Matching Size in Low Arboricity Graphs with Two Applications*
(`arXiv:2011.11706`, `main.tex:964-1127`).

## Main definitions

* `Papers.arxiv_2011_11706.VertexPartition`: a partition of `Fin n` among `t` players.
* `Papers.arxiv_2011_11706.PlayerInput`: the local view of player `i` (its owned vertices and
  their adjacency sets).
* `Papers.arxiv_2011_11706.SimultaneousProtocol`,
  `Papers.arxiv_2011_11706.SimultaneousProtocol.CommLE`,
  `Papers.arxiv_2011_11706.SimultaneousProtocol.errorProb`: the public-coin simultaneous
  communication model with per-player bit-length bound via `Cslib.BitString`.
* `Papers.arxiv_2011_11706.planarSimultaneousProtocol`: the three-thread simultaneous protocol
  with threshold `z₃ ≥ k` (where `k = ⌈n^(1/3)⌉`) and configurable Thread-2 trial count `r₂`.

## Main results

* `Papers.arxiv_2011_11706.planarSimultaneousProtocol_commLE`: explicit per-player bit
  communication bound `2 * (r₁ * s + r₂ * b² + 1) * ⌈log₂(n + 2)⌉`.
* `Papers.arxiv_2011_11706.simultaneous_protocol_planar_exact_small`: with
  `r₂ = Nat.clog 2 (16 * k) + 1`, exact matching size recovery in the small-matching branch
  (`A'(G) < k`), `(3.5 + ε)`-approximation on all planar graphs with error probability at most
  `1 / 8 ≤ 1 / 4`, and `O(n^(2/3) * (ε⁻² + log n) * log n)` bits per player.
* `Papers.arxiv_2011_11706.simultaneous_protocol_planar`: with constant `r₂ = 3`,
  `(3.5 + ε)`-approximation on all planar graphs with error probability at most `1 / 8 ≤ 1 / 4`
  and `O((n^(2/3) / ε²) * log n)` bits per player (`main.tex:89`, `267`, `1096-1127`).
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph Cslib.Probability.PMF

section SimultaneousModel

/-- A partition of the vertex set `Fin n` among `t` players (`main.tex:261-262`). -/
@[ext]
structure VertexPartition (n t : ℕ) where
  /-- Vertex subset `V_i ⊆ Fin n` assigned to player `i`. -/
  part : Fin t → Finset (Fin n)
  /-- Distinct players receive disjoint vertex sets. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (part i) (part j)
  /-- The subsets cover all vertices of `Fin n`. -/
  biUnion_eq_univ : Finset.univ.biUnion part = Finset.univ

/-- In any vertex partition of a nonempty graph (`1 ≤ n`), there is at least one player. -/
theorem VertexPartition.nonempty_players {n t : ℕ} (hn : 1 ≤ n) (P : VertexPartition n t) :
    Nonempty (Fin t) := by
  have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.biUnion P.part := by
    rw [P.biUnion_eq_univ]; exact Finset.mem_univ _
  obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp h0
  exact ⟨i⟩

/-- Every vertex `u : Fin n` belongs to a unique player `i : Fin t` in `P`. -/
theorem VertexPartition.existsUnique_owner {n t : ℕ} (P : VertexPartition n t) (u : Fin n) :
    ∃! i : Fin t, u ∈ P.part i := by
  have hu : u ∈ Finset.univ.biUnion P.part := by
    rw [P.biUnion_eq_univ]; exact Finset.mem_univ u
  obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
  refine ⟨i, hui, fun j huj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) huj hui

/-- Local input observed by a single player in the vertex-partition model (`main.tex:261-265`):
its owned vertex set `verts` together with the adjacency lists of vertices in `verts`. -/
@[ext]
structure PlayerInput (n : ℕ) where
  /-- Vertices owned by this player. -/
  verts : Finset (Fin n)
  /-- Adjacency list for each owned vertex (empty outside `verts`). -/
  adj : Fin n → Finset (Fin n)

/-- Construct player `i`'s local input from a graph `G` and vertex partition `P`. -/
def playerInputOfGraph {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : VertexPartition n t) (i : Fin t) : PlayerInput n where
  verts := P.part i
  adj u := if u ∈ P.part i then G.neighborFinset u else ∅

/-- A public-coin simultaneous communication protocol for `t` players in the vertex-partition
model (`main.tex:261-268`). -/
structure SimultaneousProtocol (n t : ℕ) (Ω Msg : Type*) where
  /-- Shared public randomness distribution. -/
  dist : PMF Ω
  /-- Message function of player `i`, depending strictly on shared randomness `ω` and player
  `i`'s own local input. -/
  send : Ω → Fin t → PlayerInput n → Msg
  /-- Referee output function depending strictly on shared randomness `ω` and the `t` messages. -/
  referee : Ω → (Fin t → Msg) → ℝ

/-- A simultaneous protocol has per-player communication complexity at most `B` bits if its message
space injects into `Cslib.BitString B`. -/
def SimultaneousProtocol.CommLE {n t : ℕ} {Ω Msg : Type*}
    (_ : SimultaneousProtocol n t Ω Msg) (B : ℕ) : Prop :=
  ∃ enc : Msg → Cslib.BitString B, Function.Injective enc

/-- Error probability of a simultaneous protocol on graph `G` and vertex partition `P` with respect
to output relation `R`. -/
noncomputable def SimultaneousProtocol.errorProb {n t : ℕ} {Ω Msg : Type*}
    (π : SimultaneousProtocol n t Ω Msg) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : VertexPartition n t) (R : ℝ → Prop) : ℝ :=
  (π.dist.toOuterMeasure
    {ω | ¬R (π.referee ω fun i ↦ π.send ω i (playerInputOfGraph G P i))}).toReal

end SimultaneousModel

section SimultaneousConstruction

/-- Threshold `k = ⌈n^(1/3)⌉` separating small and large matching sizes (`main.tex:1075`). -/
noncomputable def simThresholdK (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3))

/-- Thread-1 sample size `s = min n ⌈12.5 n / k⌉` (`main.tex:1080-1081`), clamped to `n` for
small graphs so sampling without replacement is always well-defined. -/
noncomputable def simSampleSize (n : ℕ) : ℕ :=
  min n (Nat.ceil ((12.5 : ℝ) * (n : ℝ) / (simThresholdK n : ℝ)))

/-- Color palette size `b = 100 * k` for Thread 2 (`main.tex:1085`). -/
noncomputable def simColorCount (n : ℕ) : ℕ :=
  100 * simThresholdK n

/-- Explicit per-player bit communication bound `2 * (r₁ * s + r₂ * b² + 1) * ⌈log₂(n + 2)⌉`. -/
noncomputable def simCommBits (n r₂ : ℕ) (ε : ℝ) : ℕ :=
  2 * (streamReps ε * simSampleSize n + r₂ * (simColorCount n) ^ 2 + 1) * Nat.clog 2 (n + 2)

/-- Basic bounds on `simThresholdK` and `simSampleSize` for `1 ≤ n`. -/
theorem simParams_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ simThresholdK n ∧ 1 ≤ simSampleSize n ∧ simSampleSize n ≤ n := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn_pos (by norm_num)
  have hk_pos : 1 ≤ simThresholdK n := by
    have : (1 : ℝ) ≤ (simThresholdK n : ℝ) := hpow_ge.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h12 : (0 : ℝ) < (12.5 : ℝ) * (n : ℝ) / (simThresholdK n : ℝ) := by
    have hk_r : (0 : ℝ) < (simThresholdK n : ℝ) := Nat.cast_pos.mpr hk_pos
    positivity
  have hceil_pos : 1 ≤ Nat.ceil ((12.5 : ℝ) * (n : ℝ) / (simThresholdK n : ℝ)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr h12).ne'
  exact ⟨hk_pos, le_min hn hceil_pos, min_le_left _ _⟩

/-- Concrete message sent by a single player to the referee in the three-thread protocol. -/
structure SimMsg (n s r₁ b r₂ : ℕ) where
  /-- Thread 1: for each repetition `j` and sampled slot `idx`, `(some deg(u) if owned, min deg
  among owned neighbors of u)`. -/
  thread1 : Fin r₁ → Fin s → Option (Fin (n + 1)) × Fin (n + 2)
  /-- Thread 2: for each trial `τ` and color pair `(c₁, c₂)`, canonical minimum edge in
  `E_{c₁, c₂} ∩ E^(i)` (represented as an ordered pair `(u, v)` with `u < v`). -/
  thread2 : Fin r₂ → Fin b → Fin b → Option (Fin n × Fin n)
  /-- Thread 3: shifted partial sum `n² + ∑_{u ∈ V_i} min(deg(u), 8 - deg(u))` for exact
  computation of `A'(G)`. -/
  thread3 : Fin (n * n + 4 * n + 1)

/-- Canonical product equivalence for counting `SimMsg`. -/
private def simMsgEquiv (n s r₁ b r₂ : ℕ) :
    SimMsg n s r₁ b r₂ ≃
      (Fin r₁ → Fin s → Option (Fin (n + 1)) × Fin (n + 2)) ×
      (Fin r₂ → Fin b → Fin b → Option (Fin n × Fin n)) ×
      Fin (n * n + 4 * n + 1) where
  toFun m := (m.thread1, m.thread2, m.thread3)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality bound on `SimMsg`: at most `2 ^ (2 * (r₁ * s + r₂ * b² + 1) * ⌈log₂(n + 2)⌉)`. -/
private lemma card_simMsg_le (n s r₁ b r₂ : ℕ) :
    let _ : Fintype (SimMsg n s r₁ b r₂) := Fintype.ofEquiv _ (simMsgEquiv n s r₁ b r₂).symm
    Fintype.card (SimMsg n s r₁ b r₂) ≤
      2 ^ (2 * (r₁ * s + r₂ * b ^ 2 + 1) * Nat.clog 2 (n + 2)) := by
  intro _
  rw [Fintype.card_congr (simMsgEquiv n s r₁ b r₂), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have h1 : (n + 1 + 1) * (n + 2) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : n * n + 1 ≤ (n + 2) ^ 2 := by nlinarith
  have h3 : n * n + 4 * n + 1 ≤ (n + 2) ^ 2 := by nlinarith
  have hp1 : (((n + 1 + 1) * (n + 2)) ^ s) ^ r₁ ≤ (n + 2) ^ (2 * (r₁ * s)) := by
    rw [← pow_mul]
    calc
      ((n + 1 + 1) * (n + 2)) ^ (s * r₁) ≤ ((n + 2) ^ 2) ^ (s * r₁) := Nat.pow_le_pow_left h1 _
      _ = (n + 2) ^ (2 * (r₁ * s)) := by rw [← pow_mul]; congr 1; ring
  have hp2 : (((n * n + 1) ^ b) ^ b) ^ r₂ ≤ (n + 2) ^ (2 * (r₂ * b ^ 2)) := by
    rw [← pow_mul, ← pow_mul]
    calc
      (n * n + 1) ^ (b * (b * r₂)) ≤ ((n + 2) ^ 2) ^ (b * (b * r₂)) := Nat.pow_le_pow_left h2 _
      _ = (n + 2) ^ (2 * (r₂ * b ^ 2)) := by rw [← pow_mul]; congr 1; ring
  have hprod : (((n + 1 + 1) * (n + 2)) ^ s) ^ r₁ *
      ((((n * n + 1) ^ b) ^ b) ^ r₂ * (n * n + 4 * n + 1)) ≤
      (n + 2) ^ (2 * (r₁ * s + r₂ * b ^ 2 + 1)) := by
    calc
      (((n + 1 + 1) * (n + 2)) ^ s) ^ r₁ *
          ((((n * n + 1) ^ b) ^ b) ^ r₂ * (n * n + 4 * n + 1))
          ≤ (n + 2) ^ (2 * (r₁ * s)) * ((n + 2) ^ (2 * (r₂ * b ^ 2)) * (n + 2) ^ 2) :=
            Nat.mul_le_mul hp1 (Nat.mul_le_mul hp2 h3)
      _ = (n + 2) ^ (2 * (r₁ * s) + (2 * (r₂ * b ^ 2) + 2)) := by rw [← pow_add, ← pow_add]
      _ = (n + 2) ^ (2 * (r₁ * s + r₂ * b ^ 2 + 1)) := by congr 1; ring
  have hclog : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by omega) (n + 2)
  calc
    (((n + 1 + 1) * (n + 2)) ^ s) ^ r₁ *
        ((((n * n + 1) ^ b) ^ b) ^ r₂ * (n * n + 4 * n + 1))
        ≤ (n + 2) ^ (2 * (r₁ * s + r₂ * b ^ 2 + 1)) := hprod
    _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (2 * (r₁ * s + r₂ * b ^ 2 + 1)) := Nat.pow_le_pow_left hclog _
    _ = 2 ^ (2 * (r₁ * s + r₂ * b ^ 2 + 1) * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]

/-- Public randomness space for the three-thread simultaneous protocol:
* `.1`: `r₁` independent `s`-element subsets for Thread 1,
* `.2`: `r₂` independent vertex colorings `Fin n → Fin b` for Thread 2. -/
abbrev SimRand (n s r₁ b r₂ : ℕ) : Type :=
  (Fin r₁ → SubsetsCard (Fin n) s) × (Fin r₂ → (Fin n → Fin b))

/-- Helper: integer contribution `min (deg u) (8 - deg u)` of vertex `u` to `2 * A'(G)`. -/
def vorotTermInt (d : ℕ) : ℤ :=
  min (d : ℤ) (8 - (d : ℤ))

/-- Range bound for shifted partial sum of `vorotTermInt` over any vertex set `V_i ⊆ Fin n`. -/
private lemma shifted_vorot_bound {n : ℕ} (V_i : Finset (Fin n)) (adj : Fin n → Finset (Fin n)) :
    0 ≤ (n * n : ℤ) + ∑ u ∈ V_i, vorotTermInt (adj u).card ∧
      (n * n : ℤ) + ∑ u ∈ V_i, vorotTermInt (adj u).card < (n * n + 4 * n + 1 : ℤ) := by
  have hVcard : (V_i.card : ℤ) ≤ (n : ℤ) := by
    have : V_i.card ≤ n := by simpa using Finset.card_le_univ V_i
    exact_mod_cast this
  have hlow : ∀ u ∈ V_i, -(n : ℤ) ≤ vorotTermInt (adj u).card := by
    intro u _
    have hd : ((adj u).card : ℤ) ≤ (n : ℤ) := by
      have : (adj u).card ≤ n := by simpa using Finset.card_le_univ (adj u)
      exact_mod_cast this
    simp only [vorotTermInt]
    exact le_min (by linarith) (by linarith)
  have hhigh : ∀ u ∈ V_i, vorotTermInt (adj u).card ≤ 4 := by
    intro u _
    simp only [vorotTermInt]
    rcases le_or_gt ((adj u).card : ℤ) 4 with hle | hgt
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (by linarith)
  have hsum_low : -(V_i.card : ℤ) * (n : ℤ) ≤ ∑ u ∈ V_i, vorotTermInt (adj u).card := by
    calc
      -(V_i.card : ℤ) * (n : ℤ) = ∑ _ ∈ V_i, -(n : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ V_i, vorotTermInt (adj u).card := Finset.sum_le_sum hlow
  have hsum_high : ∑ u ∈ V_i, vorotTermInt (adj u).card ≤ 4 * (V_i.card : ℤ) := by
    calc
      ∑ u ∈ V_i, vorotTermInt (adj u).card ≤ ∑ _ ∈ V_i, (4 : ℤ) := Finset.sum_le_sum hhigh
      _ = 4 * (V_i.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · nlinarith
  · linarith

/-- Canonical injective key on `Fin n × Fin n` for deterministic tie-breaking. -/
private def pairKey {n : ℕ} (p : Fin n × Fin n) : ℕ :=
  p.1.1 * n + p.2.1

/-- `pairKey` is injective on `Fin n × Fin n`. -/
private lemma pairKey_injective {n : ℕ} : Function.Injective (@pairKey n) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [pairKey] at h
  have hlt1 : b₁.1 < n := b₁.2
  have hlt2 : b₂.1 < n := b₂.2
  have ha : a₁.1 = a₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a₁.1 + 1 ≤ a₂.1 := hlt
      nlinarith
    · have : a₂.1 + 1 ≤ a₁.1 := hgt
      nlinarith
  have hb : b₁.1 = b₂.1 := by nlinarith
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

/-- Canonical minimum of a finite set of ordered vertex pairs with respect to `pairKey`. -/
private noncomputable def minOptPair {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Option (Fin n × Fin n) :=
  if h : S.Nonempty then
    let m := (S.image pairKey).min' (h.image pairKey)
    have hmem : m ∈ S.image pairKey := Finset.min'_mem _ _
    have hpos : 0 < n := Fin.pos (Classical.choose h).1
    have hlt : m < n * n := by
      obtain ⟨p, _, hpm⟩ := Finset.mem_image.mp hmem
      have h1 : p.1.1 + 1 ≤ n := p.1.2
      have h2 : p.2.1 < n := p.2.2
      rw [← hpm]
      simp only [pairKey]
      nlinarith
    some (⟨m / n, Nat.div_lt_of_lt_mul hlt⟩, ⟨m % n, Nat.mod_lt m hpos⟩)
  else none

/-- Characterization of `minOptPair S = some p`. -/
private lemma minOptPair_eq_some_iff {n : ℕ} {S : Finset (Fin n × Fin n)} {p : Fin n × Fin n} :
    minOptPair S = some p ↔ p ∈ S ∧ ∀ q ∈ S, pairKey p ≤ pairKey q := by
  unfold minOptPair
  by_cases h : S.Nonempty
  · rw [dite_eq_left h]
    dsimp only
    set m := (S.image pairKey).min' (h.image pairKey)
    have hmem : m ∈ S.image pairKey := Finset.min'_mem _ _
    obtain ⟨p₀, hp₀S, hp₀m⟩ := Finset.mem_image.mp hmem
    have hpos : 0 < n := Fin.pos (Classical.choose h).1
    have hlt : m < n * n := by
      have h1 : p₀.1.1 + 1 ≤ n := p₀.1.2
      have h2 : p₀.2.1 < n := p₀.2.2
      rw [← hp₀m]; simp only [pairKey]; nlinarith
    have hp₀_eq : (⟨m / n, Nat.div_lt_of_lt_mul hlt⟩, ⟨m % n, Nat.mod_lt m hpos⟩) = p₀ := by
      apply pairKey_injective
      simp only [pairKey]
      rw [mul_comm, Nat.div_add_mod]
      exact hp₀m.symm
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      rw [hp₀_eq]
      exact ⟨hp₀S, fun q hq ↦
        hp₀m.symm ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)⟩
    · rintro ⟨hpS, hpmin⟩
      rw [hp₀_eq]
      apply pairKey_injective
      have h1 : pairKey p₀ ≤ pairKey p :=
        hp₀m.symm ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hpS, rfl⟩)
      have h2 : pairKey p ≤ pairKey p₀ := hpmin p₀ hp₀S
      omega
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hpS, _⟩
    exact h ⟨p, hpS⟩

/-- Characterization of `minOptPair S = none`. -/
private lemma minOptPair_eq_none_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    minOptPair S = none ↔ S = ∅ := by
  unfold minOptPair
  by_cases h : S.Nonempty
  · rw [dite_eq_left h]
    simp [h.ne_empty]
  · rw [dite_eq_right h]
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Existence of a `some` witness when `S` is nonempty. -/
private lemma exists_minOptPair_of_nonempty {n : ℕ} {S : Finset (Fin n × Fin n)}
    (h : S.Nonempty) : ∃ p, minOptPair S = some p := by
  cases hm : minOptPair S with
  | some p => exact ⟨p, rfl⟩
  | none => exact False.elim (h.ne_empty (minOptPair_eq_none_iff.mp hm))

/-- Canonical minimum of `Option (Fin n × Fin n)` across all players `Fin t`. -/
private noncomputable def combineOptPair {n t : ℕ} (f : Fin t → Option (Fin n × Fin n)) :
    Option (Fin n × Fin n) :=
  let present : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun i : Fin t ↦ match f i with | some p => {p} | none => ∅
  minOptPair present

/-- Encode the cardinality of a subset of `Fin n` in `Fin (n + 2)`. -/
private def cardFin2 {n : ℕ} (S : Finset (Fin n)) : Fin (n + 2) :=
  ⟨S.card, Nat.lt_succ_of_lt (Nat.lt_succ_of_le (by
    have := Finset.card_le_univ S; simpa using this))⟩

/-- Player-local minimum neighbor degree for a query vertex `x`, encoded in `Fin (n + 2)` with
sentinel `n + 1` when no owned neighbor of `x` exists. -/
private def localMinNbrDeg {n : ℕ} (inp : PlayerInput n) (x : Fin n) : Fin (n + 2) :=
  let nbrDegs : Finset (Fin (n + 2)) :=
    (inp.verts.filter fun v ↦ x ∈ inp.adj v).image fun v ↦ cardFin2 (inp.adj v)
  if h : nbrDegs.Nonempty then nbrDegs.min' h else ⟨n + 1, Nat.lt_succ_self (n + 1)⟩

/-- Referee-side recovery of the sampled vertex degree for repetition `j`, slot `idx`. -/
private def simDegOf {n s r₁ b r₂ t : ℕ} (msgs : Fin t → SimMsg n s r₁ b r₂)
    (j : Fin r₁) (idx : Fin s) : ℕ :=
  let degs : Finset ℕ := Finset.univ.biUnion fun i : Fin t ↦
    match ((msgs i).thread1 j idx).1 with | some d => {d.1} | none => ∅
  if h : degs.Nonempty then degs.min' h else 0

/-- Referee-side recovery of the minimum neighbor degree for repetition `j`, slot `idx`. -/
private def simMinNbrOf {n s r₁ b r₂ t : ℕ} (msgs : Fin t → SimMsg n s r₁ b r₂)
    (j : Fin r₁) (idx : Fin s) : ℕ :=
  let vals : Finset ℕ := Finset.univ.image fun i : Fin t ↦ ((msgs i).thread1 j idx).2.1
  if h : vals.Nonempty then vals.min' h else n + 1

/-- Construct the three-thread simultaneous vertex-partition protocol parameterized by the
Thread-2 repetition count `r₂` and small-matching output multiplier `smallScale`
(`1` for exact `m(G)` with `r₂ = O(log k)`, or `4 / 3` for constant `r₂ = 3`). -/
noncomputable def planarSimultaneousProtocol (n t r₂ : ℕ) (ε smallScale : ℝ) (hn : 1 ≤ n) :
    SimultaneousProtocol n t
      (SimRand n (simSampleSize n) (streamReps ε) (simColorCount n) r₂)
      (SimMsg n (simSampleSize n) (streamReps ε) (simColorCount n) r₂) :=
  let s := simSampleSize n
  let r₁ := streamReps ε
  let b := simColorCount n
  let k := simThresholdK n
  let eps' := streamInnerEps ε
  have hparams := simParams_bounds hn
  have : NeZero b := ⟨by simp [b, simColorCount]; omega⟩
  have : Nonempty (SubsetsCard (Fin n) s) :=
    nonempty_subsetsCard (by simpa using hparams.2.2)
  { dist := uniformOfFintype (SimRand n s r₁ b r₂)
    send := fun ω _ inp ↦
      let sampled : Fin r₁ → Fin s → Fin n := fun j idx ↦ (ω.1 j).1.orderEmbOfFin (ω.1 j).2 idx
      -- Thread 1: for each sampled vertex `x`, report `deg(x)` if owned, and min degree of
      -- owned neighbors of `x`.
      let t1 : Fin r₁ → Fin s → Option (Fin (n + 1)) × Fin (n + 2) := fun j idx ↦
        let x := sampled j idx
        let degOpt : Option (Fin (n + 1)) :=
          if x ∈ inp.verts then
            some ⟨(inp.adj x).card, Nat.lt_succ_of_le (by
              have := Finset.card_le_univ (inp.adj x); simpa using this)⟩
          else none
        (degOpt, localMinNbrDeg inp x)
      -- Thread 2: for each trial `τ` and color pair `(c₁, c₂)` with `c₁ < c₂`, report the
      -- minimum owned canonical edge `(u, v)` (`u ∈ inp.verts`, `v ∈ inp.adj u`, `u < v`) whose
      -- colors equal `{c₁, c₂}`.
      let t2 : Fin r₂ → Fin b → Fin b → Option (Fin n × Fin n) := fun τ c₁ c₂ ↦
        if c₁ < c₂ then
          let ownedPairs : Finset (Fin n × Fin n) :=
            inp.verts.biUnion fun u ↦
              ((inp.adj u).filter fun v ↦
                u < v ∧ ({ω.2 τ u, ω.2 τ v} : Finset (Fin b)) = {c₁, c₂}).image fun v ↦ (u, v)
          minOptPair ownedPairs
        else none
      -- Thread 3: shifted partial sum for `2 * A'(G)`.
      let rawSum : ℤ := (n * n : ℤ) + ∑ u ∈ inp.verts, vorotTermInt (inp.adj u).card
      let hbd := shifted_vorot_bound inp.verts inp.adj
      let t3 : Fin (n * n + 4 * n + 1) :=
        ⟨rawSum.toNat, by omega⟩
      ⟨t1, t2, t3⟩
    referee := fun _ msgs ↦
      -- Thread 3 recovery: exact `A'(G)`.
      let twoA' : ℤ := (∑ i : Fin t, ((msgs i).thread3.1 : ℤ)) - (t : ℤ) * (n * n : ℤ)
      let z₃ : ℝ := (twoA' : ℝ) / 2
      if (k : ℝ) ≤ z₃ then
        -- Thread 1 recovery: exact `avgEstimate / (1 - eps')`.
        let raw := ((n : ℝ) / (s : ℝ)) *
          ((∑ j : Fin r₁,
            ((Finset.univ.filter fun idx : Fin s ↦
              simMinNbrOf msgs j idx ≤ simDegOf msgs j idx).card : ℝ)) / (r₁ : ℝ))
        raw / (1 - eps')
      else
        -- Thread 2 recovery: union of sampled edges across all trials and color pairs.
        let E_ref : Finset (Sym2 (Fin n)) :=
          Finset.univ.biUnion fun τ : Fin r₂ ↦
            Finset.univ.biUnion fun c₁ : Fin b ↦
              Finset.univ.biUnion fun c₂ : Fin b ↦
                match combineOptPair (fun i : Fin t ↦ (msgs i).thread2 τ c₁ c₂) with
                | some (u, v) => {s(u, v)}
                | none => ∅
        let z₂ := matchingSize (SimpleGraph.fromEdgeSet (E_ref : Set (Sym2 (Fin n))))
        smallScale * (z₂ : ℝ) }

end SimultaneousConstruction

section SimultaneousProofs

/-- Per-player bit communication bound for `planarSimultaneousProtocol`. -/
theorem planarSimultaneousProtocol_commLE (n t r₂ : ℕ) (ε smallScale : ℝ) (hn : 1 ≤ n) :
    (planarSimultaneousProtocol n t r₂ ε smallScale hn).CommLE (simCommBits n r₂ ε) := by
  let _ : Fintype (SimMsg n (simSampleSize n) (streamReps ε) (simColorCount n) r₂) :=
    Fintype.ofEquiv _
      (simMsgEquiv n (simSampleSize n) (streamReps ε) (simColorCount n) r₂).symm
  have hcard := card_simMsg_le n (simSampleSize n) (streamReps ε) (simColorCount n) r₂
  have hle : Fintype.card (SimMsg n (simSampleSize n) (streamReps ε) (simColorCount n) r₂) ≤
      Fintype.card (Cslib.BitString (simCommBits n r₂ ε)) := by
    change _ ≤ Fintype.card (Fin (simCommBits n r₂ ε) → Bool)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨e, e.injective⟩

/-- Thread 3 exactness: the referee recovers `vorotnikovaEstimator G` exactly from the `t`
messages. -/
private lemma sim_thread3_exact {n t r₂ : ℕ} (ε smallScale : ℝ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : VertexPartition n t)
    (ω : SimRand n (simSampleSize n) (streamReps ε) (simColorCount n) r₂) :
    let π := planarSimultaneousProtocol n t r₂ ε smallScale hn
    let msgs := fun i : Fin t ↦ π.send ω i (playerInputOfGraph G P i)
    (((∑ i : Fin t, ((msgs i).thread3.1 : ℤ)) - (t : ℤ) * (n * n : ℤ) : ℤ) : ℝ) / 2 =
      vorotnikovaEstimator G := by
  intro π msgs
  have hsum_i : ∀ i : Fin t,
      ((msgs i).thread3.1 : ℤ) =
        (n * n : ℤ) + ∑ u ∈ P.part i, vorotTermInt (G.degree u) := by
    intro i
    simp only [msgs, π, planarSimultaneousProtocol, playerInputOfGraph]
    have hbd := shifted_vorot_bound (P.part i)
      (fun u ↦ if u ∈ P.part i then G.neighborFinset u else ∅)
    rw [Int.toNat_of_nonneg hbd.1]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp [hu, G.card_neighborFinset_eq_degree]
  have htotal : (∑ i : Fin t, ((msgs i).thread3.1 : ℤ)) - (t : ℤ) * (n * n : ℤ) =
      ∑ u : Fin n, vorotTermInt (G.degree u) := by
    simp_rw [hsum_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [add_sub_cancel_left, ← Finset.sum_biUnion (fun i _ j _ hij ↦ P.pairwiseDisjoint hij),
      P.biUnion_eq_univ]
  rw [htotal, vorotnikovaEstimator_eq_degree, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [vorotTermInt]
  rw [Int.cast_min, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
  rcases le_total (G.degree u : ℝ) (8 - (G.degree u : ℝ)) with hle | hge
  · rw [min_eq_left hle, min_eq_left (by linarith)]
  · rw [min_eq_right hge, min_eq_right (by linarith)]
    ring

/-- Thread 1 exactness: the referee recovers `avgEstimate G s r₁ ω.1` exactly from the `t`
messages. -/
private lemma sim_thread1_exact {n t r₂ : ℕ} (ε smallScale : ℝ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : VertexPartition n t)
    (ω : SimRand n (simSampleSize n) (streamReps ε) (simColorCount n) r₂) :
    let π := planarSimultaneousProtocol n t r₂ ε smallScale hn
    let s := simSampleSize n
    let r₁ := streamReps ε
    let msgs := fun i : Fin t ↦ π.send ω i (playerInputOfGraph G P i)
    ((n : ℝ) / (s : ℝ)) *
        ((∑ j : Fin r₁,
          ((Finset.univ.filter fun idx : Fin s ↦
            simMinNbrOf msgs j idx ≤ simDegOf msgs j idx).card : ℝ)) /
          (r₁ : ℝ)) =
      avgEstimate G s r₁ ω.1 := by
  intro π s r₁ msgs
  classical
  have : Nonempty (Fin t) := P.nonempty_players hn
  rw [avgEstimate_eq_sum_div]
  simp_rw [singleTrialEstimate_eq_mul_card, Fintype.card_fin]
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  let emb := (ω.1 j).1.orderEmbOfFin (ω.1 j).2
  have hiff : ∀ idx : Fin s,
      simMinNbrOf msgs j idx ≤ simDegOf msgs j idx ↔ IsLocallySuperior G (emb idx) := by
    intro idx
    let x := emb idx
    obtain ⟨i₀, hx₀, huniq₀⟩ := P.existsUnique_owner x
    -- `simDegOf msgs j idx = G.degree x`.
    have hdeg_eq : simDegOf msgs j idx = G.degree x := by
      have hdegs : (Finset.univ.biUnion fun i : Fin t ↦
          match ((msgs i).thread1 j idx).1 with | some d => {d.1} | none => ∅) =
          {G.degree x} := by
        ext d
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton,
          msgs, π, planarSimultaneousProtocol, playerInputOfGraph]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hxi : x ∈ P.part i
          · have hi0 : i = i₀ := huniq₀ i hxi
            rw [hi0] at hi
            simpa [x, emb, hx₀, G.card_neighborFinset_eq_degree] using hi
          · simp only [x, emb, ite_eq_right hxi] at hi
            exact False.elim (Finset.notMem_empty _ hi)
        · rintro rfl
          exact ⟨i₀, by simp [x, emb, hx₀, G.card_neighborFinset_eq_degree]⟩
      unfold simDegOf
      dsimp only
      rw [hdegs, dite_eq_left (Finset.singleton_nonempty _), Finset.min'_singleton]
    -- `simMinNbrOf msgs j idx` is `≤ G.degree v` for all `v ∈ N(x)`, and is either `n + 1` or
    -- `G.degree v` for some `v ∈ N(x)`.
    have hvals_ne : (Finset.univ.image fun i : Fin t ↦ ((msgs i).thread1 j idx).2.1).Nonempty :=
      Finset.univ_nonempty.image _
    have hmin_le : ∀ v : Fin n, G.Adj x v → simMinNbrOf msgs j idx ≤ G.degree v := by
      intro v hxv
      obtain ⟨iv, hviv, _⟩ := P.existsUnique_owner v
      have hv_in : ((msgs iv).thread1 j idx).2.1 ∈
          Finset.univ.image fun i : Fin t ↦ ((msgs i).thread1 j idx).2.1 :=
        Finset.mem_image.mpr ⟨iv, Finset.mem_univ iv, rfl⟩
      have h1 : simMinNbrOf msgs j idx ≤ ((msgs iv).thread1 j idx).2.1 := by
        unfold simMinNbrOf
        dsimp only
        rw [dite_eq_left hvals_ne]
        exact Finset.min'_le _ _ hv_in
      refine h1.trans ?_
      change (localMinNbrDeg (playerInputOfGraph G P iv) x).1 ≤ G.degree v
      unfold localMinNbrDeg
      dsimp only
      have hvS : cardFin2 (G.neighborFinset v) ∈
          (((playerInputOfGraph G P iv).verts.filter fun w ↦
              x ∈ (playerInputOfGraph G P iv).adj w).image fun w ↦
            cardFin2 ((playerInputOfGraph G P iv).adj w)) := by
        refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hviv, ?_⟩, ?_⟩
        · simp [playerInputOfGraph, hviv, mem_neighborFinset, hxv.symm]
        · simp [playerInputOfGraph, hviv]
      have hSne : (((playerInputOfGraph G P iv).verts.filter fun w ↦
            x ∈ (playerInputOfGraph G P iv).adj w).image fun w ↦
          cardFin2 ((playerInputOfGraph G P iv).adj w)).Nonempty := ⟨_, hvS⟩
      rw [dite_eq_left hSne]
      have hmin_val := Fin.le_iff_val_le_val.mp (Finset.min'_le _ _ hvS)
      simpa [cardFin2, G.card_neighborFinset_eq_degree] using hmin_val
    have hmin_wit : simMinNbrOf msgs j idx = n + 1 ∨
        ∃ v : Fin n, G.Adj x v ∧ simMinNbrOf msgs j idx = G.degree v := by
      have hmem : simMinNbrOf msgs j idx ∈
          Finset.univ.image fun i : Fin t ↦ ((msgs i).thread1 j idx).2.1 := by
        unfold simMinNbrOf
        dsimp only
        rw [dite_eq_left hvals_ne]
        exact Finset.min'_mem _ hvals_ne
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      rw [← hi]
      have hloc : ((msgs i).thread1 j idx).2 = localMinNbrDeg (playerInputOfGraph G P i) x := rfl
      rw [hloc]
      unfold localMinNbrDeg
      dsimp only
      split_ifs with hSne
      · right
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSne)
        obtain ⟨hvi, hxv⟩ := Finset.mem_filter.mp hv
        have hvi' : v ∈ P.part i := hvi
        simp only [playerInputOfGraph, ite_eq_left hvi', mem_neighborFinset] at hxv
        refine ⟨v, hxv.symm, ?_⟩
        rw [← hveq]
        simp only [cardFin2, playerInputOfGraph, ite_eq_left hvi', G.card_neighborFinset_eq_degree]
      · exact Or.inl rfl
    rw [hdeg_eq, isLocallySuperior_iff_degree]
    constructor
    · intro hle
      have hne_top : simMinNbrOf msgs j idx ≠ n + 1 := by
        have hlt : G.degree x ≤ n := by
          rw [← G.card_neighborFinset_eq_degree]
          simpa using Finset.card_le_univ (G.neighborFinset x)
        omega
      rcases hmin_wit with htop | ⟨v, hxv, hveq⟩
      · exact False.elim (hne_top htop)
      · exact ⟨v, hxv, hveq ▸ hle⟩
    · rintro ⟨v, hxv, hvdeg⟩
      exact (hmin_le v hxv).trans hvdeg
  let f : ↥(Finset.univ.filter fun idx : Fin s ↦ simMinNbrOf msgs j idx ≤ simDegOf msgs j idx) →
      ↥((ω.1 j).1.filter (IsLocallySuperior G)) := fun ⟨idx, hidx⟩ ↦
    ⟨emb idx, Finset.mem_filter.mpr
      ⟨(ω.1 j).1.orderEmbOfFin_mem (ω.1 j).2 idx, (hiff idx).mp (Finset.mem_filter.mp hidx).2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨i₁, _⟩ ⟨i₂, _⟩ h ↦
        Subtype.ext (emb.injective (by simpa [f] using congrArg Subtype.val h)),
      fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨hxω, hxL⟩ := Finset.mem_filter.mp hx
    have hrange : Set.range emb = ((ω.1 j).1 : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
    obtain ⟨idx, rfl⟩ := (hrange.symm ▸ hxω : x ∈ Set.range emb)
    exact ⟨⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff idx).mpr hxL⟩⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hf
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- Nonemptiness of the ordered-pair representation of a nonempty color class. -/
private lemma canonicalPairs_nonempty {n b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin b) (K : Finset (Fin b)) (hK : (colorClassEdges G c K).Nonempty) :
    ((Finset.univ : Finset (Fin n)).biUnion fun u ↦
      ((G.neighborFinset u).filter fun v ↦
        u < v ∧ ({c u, c v} : Finset (Fin b)) = K).image fun v ↦ (u, v)).Nonempty := by
  obtain ⟨e, he⟩ := hK
  obtain ⟨heG, hcol⟩ := (mem_colorClassEdges_iff G c K e).mp he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp heG
    rw [edgeColors_mk] at hcol
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact ⟨(u, v), Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset G u v).mpr huv, hlt, hcol⟩, rfl⟩⟩⟩
    · exact ⟨(v, u), Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset G v u).mpr huv.symm, hgt,
            by simpa [Finset.pair_comm] using hcol⟩, rfl⟩⟩⟩

/-- Canonical minimum-edge selector on `colorClassEdges G c K`: converts each edge `s(u, v)` to
its ordered pair `(min u v, max u v)` and picks the `pairKey`-smallest pair via `minOptPair`. -/
private noncomputable def canonicalEdgeSel {n b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin b) (K : Finset (Fin b)) (hK : (colorClassEdges G c K).Nonempty) :
    Sym2 (Fin n) :=
  let p := Classical.choose (exists_minOptPair_of_nonempty (canonicalPairs_nonempty G c K hK))
  s(p.1, p.2)

/-- Characterization of `canonicalEdgeSel` via `minOptPair`. -/
private lemma canonicalEdgeSel_eq_of_minOptPair {n b : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (c : Fin n → Fin b) (K : Finset (Fin b))
    (hK : (colorClassEdges G c K).Nonempty) {p : Fin n × Fin n}
    (hp : minOptPair ((Finset.univ : Finset (Fin n)).biUnion fun u ↦
      ((G.neighborFinset u).filter fun v ↦
        u < v ∧ ({c u, c v} : Finset (Fin b)) = K).image fun v ↦ (u, v)) = some p) :
    canonicalEdgeSel G c K hK = s(p.1, p.2) := by
  unfold canonicalEdgeSel
  dsimp only
  have hspec := Classical.choose_spec
    (exists_minOptPair_of_nonempty (canonicalPairs_nonempty G c K hK))
  have heq : Classical.choose (exists_minOptPair_of_nonempty (canonicalPairs_nonempty G c K hK)) =
      p := Option.some.inj (hspec.symm.trans hp)
  rw [heq]

/-- `canonicalEdgeSel` is a valid selector into `colorClassEdges G c K`. -/
private lemma canonicalEdgeSel_mem {n b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin b) (K : Finset (Fin b)) (hK : (colorClassEdges G c K).Nonempty) :
    canonicalEdgeSel G c K hK ∈ colorClassEdges G c K := by
  unfold canonicalEdgeSel
  dsimp only
  have hspec := Classical.choose_spec
    (exists_minOptPair_of_nonempty (canonicalPairs_nonempty G c K hK))
  have hmem := (minOptPair_eq_some_iff.mp hspec).1
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨v, hv, hpair⟩ := Finset.mem_image.mp hu
  obtain ⟨hvnbr, _, hcol⟩ := Finset.mem_filter.mp hv
  rw [← hpair]
  exact (mem_colorClassEdges_iff G c K _).mpr
    ⟨mem_edgeFinset.mpr ((mem_neighborFinset G u v).mp hvnbr), by rwa [edgeColors_mk]⟩

/-- Thread 2 exactness: the referee's collected edge set `E_ref` equals
`sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ))`! -/
private lemma sim_thread2_eq_sampleWithSelector {n t r₂ : ℕ} (ε smallScale : ℝ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : VertexPartition n t)
    (ω : SimRand n (simSampleSize n) (streamReps ε) (simColorCount n) r₂) :
    let π := planarSimultaneousProtocol n t r₂ ε smallScale hn
    let b := simColorCount n
    let msgs := fun i : Fin t ↦ π.send ω i (playerInputOfGraph G P i)
    (Finset.univ.biUnion fun τ : Fin r₂ ↦
      Finset.univ.biUnion fun c₁ : Fin b ↦
        Finset.univ.biUnion fun c₂ : Fin b ↦
          match combineOptPair (fun i : Fin t ↦ (msgs i).thread2 τ c₁ c₂) with
          | some (u, v) => {s(u, v)}
          | none => ∅) =
      sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) := by
  intro π b msgs
  -- Helper: for fixed `τ` and `c₁ < c₂`, `combineOptPair` produces the exact global min pair!
  have hcomb : ∀ (τ : Fin r₂) (c₁ c₂ : Fin b), c₁ < c₂ →
      let K : Finset (Fin b) := {c₁, c₂}
      let allPairs : Finset (Fin n × Fin n) :=
        (Finset.univ : Finset (Fin n)).biUnion fun u ↦
          ((G.neighborFinset u).filter fun v ↦
            u < v ∧ ({ω.2 τ u, ω.2 τ v} : Finset (Fin b)) = K).image fun v ↦ (u, v)
      combineOptPair (fun i : Fin t ↦ (msgs i).thread2 τ c₁ c₂) = minOptPair allPairs := by
    intro τ c₁ c₂ hlt K allPairs
    let partPairs (i : Fin t) : Finset (Fin n × Fin n) :=
      (P.part i).biUnion fun u ↦
        ((G.neighborFinset u).filter fun v ↦
          u < v ∧ ({ω.2 τ u, ω.2 τ v} : Finset (Fin b)) = K).image fun v ↦ (u, v)
    have hmsg_eq : ∀ i : Fin t, (msgs i).thread2 τ c₁ c₂ = minOptPair (partPairs i) := by
      intro i
      simp only [msgs, π, planarSimultaneousProtocol, playerInputOfGraph, ite_eq_left hlt]
      congr 1
      refine Finset.biUnion_congr rfl fun u hu ↦ ?_
      simp [hu, K]
    have hall_union : Finset.univ.biUnion partPairs = allPairs := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partPairs, allPairs]
      constructor
      · rintro ⟨i, u, _, hu⟩
        exact ⟨u, hu⟩
      · rintro ⟨u, hu⟩
        obtain ⟨i, hui, _⟩ := P.existsUnique_owner u
        exact ⟨i, u, hui, hu⟩
    simp_rw [combineOptPair, hmsg_eq]
    let present : Finset (Fin n × Fin n) :=
      Finset.univ.biUnion fun i : Fin t ↦
        match minOptPair (partPairs i) with | some p => {p} | none => ∅
    change minOptPair present = minOptPair allPairs
    by_cases hall_ne : allPairs.Nonempty
    · obtain ⟨p_all, hp_all⟩ := exists_minOptPair_of_nonempty hall_ne
      obtain ⟨hp_all_mem, hp_all_min⟩ := minOptPair_eq_some_iff.mp hp_all
      rw [hp_all, minOptPair_eq_some_iff]
      have hpres_sub : present ⊆ allPairs := by
        intro q hq
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
        cases hm : minOptPair (partPairs i) with
        | none => rw [hm] at hi; exact False.elim (Finset.notMem_empty _ hi)
        | some r =>
          rw [hm, Finset.mem_singleton] at hi
          subst hi
          exact hall_union ▸ Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, (minOptPair_eq_some_iff.mp hm).1⟩
      have hp_all_pres : p_all ∈ present := by
        have hmem_u : p_all ∈ Finset.univ.biUnion partPairs := hall_union.symm ▸ hp_all_mem
        obtain ⟨i, _, hi_in⟩ := Finset.mem_biUnion.mp hmem_u
        have hp_i : minOptPair (partPairs i) = some p_all := by
          rw [minOptPair_eq_some_iff]
          exact ⟨hi_in, fun q hq ↦ hp_all_min q (hall_union ▸
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩)⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hp_i, Finset.mem_singleton]⟩
      exact ⟨hp_all_pres, fun q hq ↦ hp_all_min q (hpres_sub hq)⟩
    · have hall_empty : allPairs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hall_ne
      have hpres_empty : present = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
        cases hm : minOptPair (partPairs i) with
        | none => rw [hm] at hi; exact Finset.notMem_empty _ hi
        | some r =>
          rw [hm, Finset.mem_singleton] at hi
          exact hall_ne ⟨r, hall_union ▸ Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, (minOptPair_eq_some_iff.mp hm).1⟩⟩
      rw [minOptPair_eq_none_iff.mpr hpres_empty, minOptPair_eq_none_iff.mpr hall_empty]
  ext e
  rw [mem_sampleWithSelector_iff]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨τ, c₁, c₂, he⟩
    by_cases hlt : c₁ < c₂
    · rw [hcomb τ c₁ c₂ hlt] at he
      let K : Finset (Fin b) := {c₁, c₂}
      have hKmem : K ∈ (Finset.univ : Finset (Fin b)).powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
      let allPairs : Finset (Fin n × Fin n) :=
        (Finset.univ : Finset (Fin n)).biUnion fun u ↦
          ((G.neighborFinset u).filter fun v ↦
            u < v ∧ ({ω.2 τ u, ω.2 τ v} : Finset (Fin b)) = K).image fun v ↦ (u, v)
      cases hm : minOptPair allPairs with
      | some p =>
        rw [hm, Finset.mem_singleton] at he
        have hp_mem := (minOptPair_eq_some_iff.mp hm).1
        have hK_ne : (colorClassEdges G (ω.2 τ) K).Nonempty := by
          obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hp_mem
          obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hu
          obtain ⟨hvnbr, _, hcol⟩ := Finset.mem_filter.mp hv
          exact ⟨s(u, v), (mem_colorClassEdges_iff G (ω.2 τ) K _).mpr
            ⟨mem_edgeFinset.mpr ((mem_neighborFinset G u v).mp hvnbr), by rwa [edgeColors_mk]⟩⟩
        refine ⟨τ, (mem_sampleOneWithSelector_iff G (ω.2 τ) _ e).mpr ⟨K, hKmem, hK_ne, ?_⟩⟩
        rw [he, canonicalEdgeSel_eq_of_minOptPair G (ω.2 τ) K hK_ne hm]
      | none =>
        rw [hm] at he
        exact False.elim (Finset.notMem_empty _ he)
    · have hnone : combineOptPair (fun i : Fin t ↦ (msgs i).thread2 τ c₁ c₂) = none := by
        have h0 : ∀ i : Fin t, (msgs i).thread2 τ c₁ c₂ = none := fun i ↦ by
          simp [msgs, π, planarSimultaneousProtocol, hlt]
        unfold combineOptPair
        exact minOptPair_eq_none_iff.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
          dsimp only at hi
          rw [h0 i] at hi
          exact Finset.notMem_empty _ hi)
      rw [hnone] at he
      exact False.elim (Finset.notMem_empty _ he)
  · rintro ⟨τ, he1⟩
    obtain ⟨K, hKmem, hK_ne, he⟩ := (mem_sampleOneWithSelector_iff G (ω.2 τ) _ e).mp he1
    have hKcard : K.card = 2 := (Finset.mem_powersetCard.mp hKmem).2
    obtain ⟨a, b', hab, rfl⟩ := Finset.card_eq_two.mp hKcard
    have hall_ne : ((Finset.univ : Finset (Fin n)).biUnion fun u ↦
        ((G.neighborFinset u).filter fun v ↦
          u < v ∧ ({ω.2 τ u, ω.2 τ v} : Finset (Fin b)) = {a, b'}).image
          fun v ↦ (u, v)).Nonempty := by
      obtain ⟨e', he'⟩ := hK_ne
      obtain ⟨he'G, hcol⟩ := (mem_colorClassEdges_iff G (ω.2 τ) {a, b'} e').mp he'
      induction e' using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he'G
        rw [edgeColors_mk] at hcol
        rcases lt_or_gt_of_ne huv.ne with huv_lt | huv_gt
        · exact ⟨(u, v), Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
            Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
              ⟨(mem_neighborFinset G u v).mpr huv, huv_lt, hcol⟩, rfl⟩⟩⟩
        · exact ⟨(v, u), Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
              ⟨(mem_neighborFinset G v u).mpr huv.symm, huv_gt,
                by simpa [Finset.pair_comm] using hcol⟩, rfl⟩⟩⟩
    obtain ⟨p, hp⟩ := exists_minOptPair_of_nonempty hall_ne
    have he_eq : e = s(p.1, p.2) :=
      he.trans (canonicalEdgeSel_eq_of_minOptPair G (ω.2 τ) {a, b'} hK_ne hp)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨τ, a, b', ?_⟩
      rw [hcomb τ a b' hlt, hp, Finset.mem_singleton]
      exact he_eq
    · refine ⟨τ, b', a, ?_⟩
      rw [hcomb τ b' a hgt]
      have hpair_comm : ({b', a} : Finset (Fin b)) = {a, b'} := Finset.pair_comm b' a
      simp only [hpair_comm, hp, Finset.mem_singleton]
      exact he_eq

/-- Combined referee evaluation for `planarSimultaneousProtocol` in terms of Threads 1--3. -/
private lemma planarSim_referee_eq {n t r₂ : ℕ} (ε smallScale : ℝ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : VertexPartition n t)
    (ω : SimRand n (simSampleSize n) (streamReps ε) (simColorCount n) r₂) :
    let π := planarSimultaneousProtocol n t r₂ ε smallScale hn
    π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) =
      if (simThresholdK n : ℝ) ≤ vorotnikovaEstimator G then
        avgEstimate G (simSampleSize n) (streamReps ε) ω.1 / (1 - streamInnerEps ε)
      else
        smallScale * (matchingSize (SimpleGraph.fromEdgeSet
          (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
            Set (Sym2 (Fin n)))) : ℝ) := by
  intro π
  let msgs := fun i : Fin t ↦ π.send ω i (playerInputOfGraph G P i)
  have h3 := sim_thread3_exact ε smallScale hn G P ω
  have h1 := sim_thread1_exact ε smallScale hn G P ω
  have h2 := sim_thread2_eq_sampleWithSelector ε smallScale hn G P ω
  dsimp only [π, msgs] at h3 h1 h2 ⊢
  change (if (simThresholdK n : ℝ) ≤
      (((∑ i : Fin t, ((msgs i).thread3.1 : ℤ)) - (t : ℤ) * (n * n : ℤ) : ℤ) : ℝ) / 2 then
    ((n : ℝ) / (simSampleSize n : ℝ)) *
      ((∑ j : Fin (streamReps ε),
        ((Finset.univ.filter fun idx : Fin (simSampleSize n) ↦
          simMinNbrOf msgs j idx ≤ simDegOf msgs j idx).card : ℝ)) /
        (streamReps ε : ℝ)) / (1 - streamInnerEps ε)
  else
    smallScale * (matchingSize (SimpleGraph.fromEdgeSet
      ((Finset.univ.biUnion fun τ : Fin r₂ ↦
        Finset.univ.biUnion fun c₁ : Fin (simColorCount n) ↦
          Finset.univ.biUnion fun c₂ : Fin (simColorCount n) ↦
            match combineOptPair (fun i : Fin t ↦ (msgs i).thread2 τ c₁ c₂) with
            | some (u, v) => {s(u, v)}
            | none => ∅) : Set (Sym2 (Fin n)))) : ℝ)) = _
  rw [h3, h1, h2]

/-- Marginal probability of an event depending only on the first coordinate of a uniform product. -/
private lemma uniform_prod_fst_prob {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (P : α → Prop) :
    ((uniformOfFintype (α × β)).toOuterMeasure {p | P p.1}).toReal =
      ((uniformOfFintype α).toOuterMeasure {a | P a}).toReal := by
  classical
  rw [uniformOfFintype_prob_eq, uniformOfFintype_prob_eq]
  have hfilt : (Finset.univ.filter fun p : α × β ↦ P p.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩; simp
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Marginal probability of an event depending only on the second coordinate of a uniform
product. -/
private lemma uniform_prod_snd_prob {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (P : β → Prop) :
    ((uniformOfFintype (α × β)).toOuterMeasure {p | P p.2}).toReal =
      ((uniformOfFintype β).toOuterMeasure {b | P b}).toReal := by
  classical
  rw [uniformOfFintype_prob_eq, uniformOfFintype_prob_eq]
  have hfilt : (Finset.univ.filter fun p : α × β ↦ P p.2) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ.filter P) := by
    ext ⟨a, b⟩; simp
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Large-matching branch correctness shared by both simultaneous protocols: whenever
`simThresholdK n ≤ vorotnikovaEstimator G`, Thread 1 returns a `(3.5 + ε)`-approximation with
error probability at most `1 / 8`. -/
private lemma sim_large_branch_error_le {n t r₂ : ℕ} (hn : 1 ≤ n) {ε smallScale : ℝ} (hε : 0 < ε)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hP : G.IsTopologicallyPlanar)
    (P : VertexPartition n t) (hlarge : (simThresholdK n : ℝ) ≤ vorotnikovaEstimator G) :
    (planarSimultaneousProtocol n t r₂ ε smallScale hn).errorProb G P
      (fun est ↦ (matchingSize G : ℝ) ≤ est ∧ est ≤ (3.5 + ε) * (matchingSize G : ℝ)) ≤ 1 / 8 := by
  classical
  let s := simSampleSize n
  let r₁ := streamReps ε
  let b := simColorCount n
  let k := simThresholdK n
  let eps' := streamInnerEps ε
  have ⟨hk_pos, hs_pos, hs_le⟩ := simParams_bounds hn
  have : NeZero b := ⟨by simp [b, simColorCount]; omega⟩
  have : Nonempty (SubsetsCard (Fin n) s) := nonempty_subsetsCard (by simpa using hs_le)
  have heps'_pos : 0 < eps' := streamInnerEps_pos hε
  have heps'_half : eps' ≤ 1 / 2 := streamInnerEps_le_half ε
  have heps'_eps : eps' ≤ ε / 16 := streamInnerEps_le_div ε
  have h1m_pos : 0 < 1 - eps' := by linarith
  have hA'_ub := (vorotnikova_estimator_bounds hP).2
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hlarge' : (k : ℝ) ≤ vorotnikovaEstimator G := hlarge
  have h125 : (12.5 : ℝ) = 25 / 2 := by norm_num
  have hm_ge : (k : ℝ) / 12.5 ≤ (matchingSize G : ℝ) := by
    rw [h125] at hA'_ub ⊢
    linarith
  have hm_pos : 0 < matchingSize G := by
    have : (0 : ℝ) < (matchingSize G : ℝ) := by
      rw [h125] at hm_ge; linarith
    exact_mod_cast this
  have hm_le_L : matchingSize G ≤ locallySuperiorCount G := matchingSize_le_locallySuperiorCount G
  have hL_pos : 0 < locallySuperiorCount G := by omega
  have hL_ge : (k : ℝ) / 12.5 ≤ (locallySuperiorCount G : ℝ) :=
    hm_ge.trans (by exact_mod_cast hm_le_L)
  have hL_le_planar : (locallySuperiorCount G : ℝ) ≤ 3.5 * (matchingSize G : ℝ) :=
    (locallySuperiorCount_le_planar hP).2
  have hs_ge : (Fintype.card (Fin n) : ℝ) / (locallySuperiorCount G : ℝ) ≤ (s : ℝ) := by
    rw [Fintype.card_fin]
    have hL_r : (0 : ℝ) < (locallySuperiorCount G : ℝ) := Nat.cast_pos.mpr hL_pos
    rcases le_total n (Nat.ceil ((12.5 : ℝ) * (n : ℝ) / (k : ℝ))) with hmin | hmin
    · have hs_eq : s = n := min_eq_left hmin
      rw [hs_eq, div_le_iff₀ hL_r]
      have h1 : (1 : ℝ) ≤ (locallySuperiorCount G : ℝ) := by exact_mod_cast hL_pos
      nlinarith
    · have hs_eq : s = Nat.ceil ((12.5 : ℝ) * (n : ℝ) / (k : ℝ)) := min_eq_right hmin
      rw [hs_eq]
      have hceil : (12.5 : ℝ) * (n : ℝ) / (k : ℝ) ≤
          (Nat.ceil ((12.5 : ℝ) * (n : ℝ) / (k : ℝ)) : ℝ) := Nat.le_ceil _
      refine le_trans ?_ hceil
      rw [div_le_div_iff₀ hL_r (by linarith), h125]
      rw [h125] at hL_ge
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  have halg := (highLevelEstimator_prob_bound G heps'_pos hL_pos (by simpa using hs_le) hs_ge).1
  rw [highLevelEstimatorPMF_toOuterMeasure] at halg
  have hr1_eq : r₁ = Nat.ceil (8 / eps' ^ 2) := streamReps_eq_ceil ε
  have hsub : {ω : SimRand n s r₁ b r₂ |
      ¬((matchingSize G : ℝ) ≤
          (planarSimultaneousProtocol n t r₂ ε smallScale hn).referee ω
            (fun i ↦ (planarSimultaneousProtocol n t r₂ ε smallScale hn).send ω i
              (playerInputOfGraph G P i)) ∧
        (planarSimultaneousProtocol n t r₂ ε smallScale hn).referee ω
            (fun i ↦ (planarSimultaneousProtocol n t r₂ ε smallScale hn).send ω i
              (playerInputOfGraph G P i)) ≤ (3.5 + ε) * (matchingSize G : ℝ))} ⊆
      {ω : SimRand n s r₁ b r₂ |
        eps' * (locallySuperiorCount G : ℝ) <
          |avgEstimate G s r₁ ω.1 - (locallySuperiorCount G : ℝ)|} := by
    intro ω hbad
    by_contra hgood
    simp only [Set.mem_ofPred_eq, not_lt] at hgood
    apply hbad
    have href : (planarSimultaneousProtocol n t r₂ ε smallScale hn).referee ω
        (fun i ↦ (planarSimultaneousProtocol n t r₂ ε smallScale hn).send ω i
          (playerInputOfGraph G P i)) = avgEstimate G s r₁ ω.1 / (1 - eps') := by
      rw [planarSim_referee_eq ε smallScale hn G P ω, ite_eq_left hlarge]
    rw [href]
    have habs := abs_le.mp hgood
    have hlow_Y : (1 - eps') * (locallySuperiorCount G : ℝ) ≤ avgEstimate G s r₁ ω.1 := by linarith
    have hhigh_Y : avgEstimate G s r₁ ω.1 ≤ (1 + eps') * (locallySuperiorCount G : ℝ) := by linarith
    have hm_le_Lr : (matchingSize G : ℝ) ≤ (locallySuperiorCount G : ℝ) := by exact_mod_cast hm_le_L
    have hm_nonneg : (0 : ℝ) ≤ (matchingSize G : ℝ) := Nat.cast_nonneg _
    constructor
    · rw [le_div_iff₀ h1m_pos]; nlinarith
    · rw [div_le_iff₀ h1m_pos]
      have hcoeff : (1 + eps') * 3.5 ≤ (3.5 + ε) * (1 - eps') := by nlinarith
      have h1 : (1 + eps') * (locallySuperiorCount G : ℝ) ≤
          (1 + eps') * (3.5 * (matchingSize G : ℝ)) := by nlinarith
      have h2 : (1 + eps') * (3.5 * (matchingSize G : ℝ)) ≤
          (3.5 + ε) * (matchingSize G : ℝ) * (1 - eps') := by
        have : (1 + eps') * 3.5 * (matchingSize G : ℝ) ≤
            (3.5 + ε) * (1 - eps') * (matchingSize G : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hm_nonneg
        linarith
      linarith
  unfold SimultaneousProtocol.errorProb
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((uniformOfFintype (SimRand n s r₁ b r₂)).toOuterMeasure.mono hsub)
  refine hmono.trans ?_
  rw [uniform_prod_fst_prob (fun ω₁ ↦
    eps' * (locallySuperiorCount G : ℝ) < |avgEstimate G s r₁ ω₁ - (locallySuperiorCount G : ℝ)|)]
  have hcast : ∀ m₁ m₂ : ℕ, m₁ = m₂ →
      ((uniformOfFintype (Fin m₁ → SubsetsCard (Fin n) s)).toOuterMeasure
        {a | eps' * (locallySuperiorCount G : ℝ) <
          |avgEstimate G s m₁ a - (locallySuperiorCount G : ℝ)|}).toReal =
      ((uniformOfFintype (Fin m₂ → SubsetsCard (Fin n) s)).toOuterMeasure
        {a | eps' * (locallySuperiorCount G : ℝ) <
          |avgEstimate G s m₂ a - (locallySuperiorCount G : ℝ)|}).toReal := by
    rintro _ _ rfl; rfl
  rw [hcast r₁ (Nat.ceil (8 / eps' ^ 2)) hr1_eq]
  exact halg

/-- **Simultaneous Protocol Theorem — Exact Small-Matching Version** (`main.tex:1074-1127`,
with threshold repaired to `z₃ ≥ k`): using `r₂ = Nat.clog 2 (16 * k) + 1` trials in Thread 2,
on every finite topologically planar graph `G` on `Fin n` (`n ≥ 1`) and every `t`-player vertex
partition `P`:
1. Each player sends at most `simCommBits n (Nat.clog 2 (16 * simThresholdK n) + 1) ε` bits
   (`O(n^(2/3) * (ε⁻² + log n) * log n)` bits).
2. In the small-matching branch (`A'(G) < k`), the protocol recovers the **exact** matching size
   `m(G)` with error probability at most `1 / 8`.
3. Overall, the protocol outputs `est` with `m(G) ≤ est ≤ (3.5 + ε) * m(G)` with error
   probability at most `1 / 8 ≤ 1 / 4` (success probability at least `7 / 8 ≥ 3 / 4`). -/
theorem simultaneous_protocol_planar_exact_small {n t : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hP : G.IsTopologicallyPlanar)
    (P : VertexPartition n t) :
    let r₂ := Nat.clog 2 (16 * simThresholdK n) + 1
    let π := planarSimultaneousProtocol n t r₂ ε 1 hn
    π.CommLE (simCommBits n r₂ ε) ∧
      (vorotnikovaEstimator G < (simThresholdK n : ℝ) →
        π.errorProb G P (fun est ↦ est = (matchingSize G : ℝ)) ≤ 1 / 8) ∧
      π.errorProb G P
        (fun est ↦ (matchingSize G : ℝ) ≤ est ∧
          est ≤ (3.5 + ε) * (matchingSize G : ℝ)) ≤ 1 / 4 := by
  classical
  intro r₂ π
  refine ⟨planarSimultaneousProtocol_commLE n t r₂ ε 1 hn, ?_, ?_⟩
  · -- Small-matching exactness bound.
    intro hsmall
    let s := simSampleSize n
    let r₁ := streamReps ε
    let b := simColorCount n
    let k := simThresholdK n
    have ⟨hk_pos, _, hs_le⟩ := simParams_bounds hn
    have : NeZero b := ⟨by simp [b, simColorCount]; omega⟩
    have : Nonempty (SubsetsCard (Fin n) s) := nonempty_subsetsCard (by simpa using hs_le)
    have hm_lt_k : matchingSize G ≤ k := by
      have hlb := (vorotnikova_estimator_bounds hP).1
      have : (matchingSize G : ℝ) < (k : ℝ) := hlb.trans_lt hsmall
      exact le_of_lt (by exact_mod_cast this)
    have hsub : {ω : SimRand n s r₁ b r₂ |
        ¬(π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) = (matchingSize G : ℝ))} ⊆
        {ω : SimRand n s r₁ b r₂ |
          matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
              Set (Sym2 (Fin n)))) < matchingSize G} := by
      intro ω hbad
      by_contra hge
      simp only [Set.mem_ofPred_eq, not_lt] at hge
      apply hbad
      have href : π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) =
          1 * (matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
              Set (Sym2 (Fin n)))) : ℝ) := by
        rw [planarSim_referee_eq ε 1 hn G P ω, ite_eq_right (not_le_of_gt hsmall)]
      have hle_G : matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
              Set (Sym2 (Fin n)))) ≤ matchingSize G := by
        refine matchingSize_mono fun u v huv ↦ ?_
        have he := ((fromEdgeSet_adj _).mp huv).1
        exact mem_edgeFinset.mp (sampleWithSelector_subset G ω.2 _
          (fun τ K hK ↦ canonicalEdgeSel_mem G (ω.2 τ) K hK) he)
      have heq : matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
              Set (Sym2 (Fin n)))) = matchingSize G := le_antisymm hle_G hge
      rw [href, heq, one_mul]
    unfold SimultaneousProtocol.errorProb
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (SimRand n s r₁ b r₂)).toOuterMeasure.mono hsub)
    refine hmono.trans ?_
    rw [uniform_prod_snd_prob (fun cs ↦
      matchingSize (SimpleGraph.fromEdgeSet
        (sampleWithSelector G cs (fun τ ↦ canonicalEdgeSel G (cs τ)) :
          Set (Sym2 (Fin n)))) < matchingSize G)]
    have hbd := sampleWithSelector_exact_prob_bound (r := r₂) G hk_pos hm_lt_k
      (fun cs τ ↦ canonicalEdgeSel G (cs τ)) (fun cs τ K hK ↦ canonicalEdgeSel_mem G (cs τ) K hK)
    dsimp only at hbd
    refine hbd.trans ?_
    have hpow2 : 16 * k ≤ 2 ^ Nat.clog 2 (16 * k) := Nat.le_pow_clog (by omega) (16 * k)
    have hpow2_r : 16 * (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (16 * k) := by exact_mod_cast hpow2
    have h4 : (4 : ℝ) ^ r₂ = ((2 : ℝ) ^ Nat.clog 2 (16 * k)) ^ 2 * 4 := by
      simp only [r₂, k]
      rw [pow_add, pow_one, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2,
        pow_mul]
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8), h4]
    nlinarith
  · -- Combined guarantee on all planar graphs.
    by_cases hlarge : (simThresholdK n : ℝ) ≤ vorotnikovaEstimator G
    · exact (sim_large_branch_error_le hn hε hP P hlarge).trans (by norm_num)
    · push Not at hlarge
      have hexact : π.errorProb G P (fun est ↦ est = (matchingSize G : ℝ)) ≤ 1 / 8 := by
        -- Reuse the small-matching bound proved above via monotonicity of `errorProb`.
        let s := simSampleSize n
        let r₁ := streamReps ε
        let b := simColorCount n
        let k := simThresholdK n
        have ⟨hk_pos, _, hs_le⟩ := simParams_bounds hn
        have : NeZero b := ⟨by simp [b, simColorCount]; omega⟩
        have : Nonempty (SubsetsCard (Fin n) s) := nonempty_subsetsCard (by simpa using hs_le)
        have hm_lt_k : matchingSize G ≤ k := by
          have hlb := (vorotnikova_estimator_bounds hP).1
          have : (matchingSize G : ℝ) < (k : ℝ) := hlb.trans_lt hlarge
          exact le_of_lt (by exact_mod_cast this)
        have hsub : {ω : SimRand n s r₁ b r₂ |
            ¬(π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) =
              (matchingSize G : ℝ))} ⊆
            {ω : SimRand n s r₁ b r₂ |
              matchingSize (SimpleGraph.fromEdgeSet
                (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
                  Set (Sym2 (Fin n)))) < matchingSize G} := by
          intro ω hbad
          by_contra hge
          simp only [Set.mem_ofPred_eq, not_lt] at hge
          apply hbad
          have href : π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) =
              1 * (matchingSize (SimpleGraph.fromEdgeSet
                (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
                  Set (Sym2 (Fin n)))) : ℝ) := by
            rw [planarSim_referee_eq ε 1 hn G P ω, ite_eq_right (not_le_of_gt hlarge)]
          have hle_G : matchingSize (SimpleGraph.fromEdgeSet
                (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
                  Set (Sym2 (Fin n)))) ≤ matchingSize G := by
            refine matchingSize_mono fun u v huv ↦ ?_
            have he := ((fromEdgeSet_adj _).mp huv).1
            exact mem_edgeFinset.mp (sampleWithSelector_subset G ω.2 _
              (fun τ K hK ↦ canonicalEdgeSel_mem G (ω.2 τ) K hK) he)
          rw [href, le_antisymm hle_G hge, one_mul]
        unfold SimultaneousProtocol.errorProb
        have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((uniformOfFintype (SimRand n s r₁ b r₂)).toOuterMeasure.mono hsub)
        refine hmono.trans ?_
        rw [uniform_prod_snd_prob (fun cs ↦
          matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G cs (fun τ ↦ canonicalEdgeSel G (cs τ)) :
              Set (Sym2 (Fin n)))) < matchingSize G)]
        have hbd := sampleWithSelector_exact_prob_bound (r := r₂) G hk_pos hm_lt_k
          (fun cs τ ↦ canonicalEdgeSel G (cs τ))
          (fun cs τ K hK ↦ canonicalEdgeSel_mem G (cs τ) K hK)
        dsimp only at hbd
        refine hbd.trans ?_
        have hpow2 : 16 * k ≤ 2 ^ Nat.clog 2 (16 * k) := Nat.le_pow_clog (by omega) (16 * k)
        have hpow2_r : 16 * (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (16 * k) := by exact_mod_cast hpow2
        have h4 : (4 : ℝ) ^ r₂ = ((2 : ℝ) ^ Nat.clog 2 (16 * k)) ^ 2 * 4 := by
          simp only [r₂, k]
          rw [pow_add, pow_one, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2,
            pow_mul]
        have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8),
          h4]
        nlinarith
      have hsub_approx :
          {ω | ¬((matchingSize G : ℝ) ≤
              π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) ∧
            π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) ≤
              (3.5 + ε) * (matchingSize G : ℝ))} ⊆
          {ω | ¬(π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) =
            (matchingSize G : ℝ))} := by
        intro ω hbad heq
        apply hbad
        rw [heq]
        have hm_nonneg : (0 : ℝ) ≤ (matchingSize G : ℝ) := Nat.cast_nonneg _
        exact ⟨le_rfl, by nlinarith⟩
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (π.dist.toOuterMeasure.mono hsub_approx)
      exact (hmono.trans hexact).trans (by norm_num)

/-- **Simultaneous Protocol Theorem — `O((n^(2/3) / ε²) log n)`-Bit Version** (`main.tex:89`,
`267`, `1096-1127`): using `r₂ = 3` constant trials in Thread 2 and threshold `z₃ ≥ k`, on every
finite topologically planar graph `G` on `Fin n` (`n ≥ 1`) and every `t`-player vertex partition
`P`, the protocol outputs `est` satisfying `m(G) ≤ est ≤ (3.5 + ε) * m(G)` with error probability
at most `1 / 8 ≤ 1 / 4` (success probability at least `7 / 8 ≥ 3 / 4`), while each player sends
at most `simCommBits n 3 ε = O((n^(2/3) / ε²) log n)` bits (`O(n^(2/3) / ε²)` words). -/
theorem simultaneous_protocol_planar {n t : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hP : G.IsTopologicallyPlanar)
    (P : VertexPartition n t) :
    let π := planarSimultaneousProtocol n t 3 ε (4 / 3) hn
    π.CommLE (simCommBits n 3 ε) ∧
      π.errorProb G P
        (fun est ↦ (matchingSize G : ℝ) ≤ est ∧
          est ≤ (3.5 + ε) * (matchingSize G : ℝ)) ≤ 1 / 4 := by
  classical
  intro π
  refine ⟨planarSimultaneousProtocol_commLE n t 3 ε (4 / 3) hn, ?_⟩
  by_cases hlarge : (simThresholdK n : ℝ) ≤ vorotnikovaEstimator G
  · exact (sim_large_branch_error_le hn hε hP P hlarge).trans (by norm_num)
  · push Not at hlarge
    let s := simSampleSize n
    let r₁ := streamReps ε
    let b := simColorCount n
    let k := simThresholdK n
    have ⟨hk_pos, _, hs_le⟩ := simParams_bounds hn
    have : NeZero b := ⟨by simp [b, simColorCount]; omega⟩
    have : Nonempty (SubsetsCard (Fin n) s) := nonempty_subsetsCard (by simpa using hs_le)
    have hm_lt_k : matchingSize G ≤ k := by
      have hlb := (vorotnikova_estimator_bounds hP).1
      have : (matchingSize G : ℝ) < (k : ℝ) := hlb.trans_lt hlarge
      exact le_of_lt (by exact_mod_cast this)
    have hsub : {ω : SimRand n s r₁ b 3 |
        ¬((matchingSize G : ℝ) ≤
            π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) ∧
          π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) ≤
            (3.5 + ε) * (matchingSize G : ℝ))} ⊆
        {ω : SimRand n s r₁ b 3 |
          (matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
              Set (Sym2 (Fin n)))) : ℝ) < (3 / 4 : ℝ) * (matchingSize G : ℝ)} := by
      intro ω hbad
      by_contra hge
      simp only [Set.mem_ofPred_eq, not_lt] at hge
      apply hbad
      have href : π.referee ω (fun i ↦ π.send ω i (playerInputOfGraph G P i)) =
          (4 / 3 : ℝ) * (matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
              Set (Sym2 (Fin n)))) : ℝ) := by
        rw [planarSim_referee_eq ε (4 / 3) hn G P ω, ite_eq_right (not_le_of_gt hlarge)]
      have hle_G : (matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G ω.2 (fun τ ↦ canonicalEdgeSel G (ω.2 τ)) :
              Set (Sym2 (Fin n)))) : ℝ) ≤ (matchingSize G : ℝ) := by
        exact_mod_cast matchingSize_mono fun u v huv ↦
          mem_edgeFinset.mp (sampleWithSelector_subset G ω.2 _
            (fun τ K hK ↦ canonicalEdgeSel_mem G (ω.2 τ) K hK) ((fromEdgeSet_adj _).mp huv).1)
      rw [href]
      have hm_nonneg : (0 : ℝ) ≤ (matchingSize G : ℝ) := Nat.cast_nonneg _
      exact ⟨by linarith, by nlinarith⟩
    unfold SimultaneousProtocol.errorProb
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (SimRand n s r₁ b 3)).toOuterMeasure.mono hsub)
    refine hmono.trans ?_
    rw [uniform_prod_snd_prob (fun cs ↦
      (matchingSize (SimpleGraph.fromEdgeSet
        (sampleWithSelector G cs (fun τ ↦ canonicalEdgeSel G (cs τ)) :
          Set (Sym2 (Fin n)))) : ℝ) < (3 / 4 : ℝ) * (matchingSize G : ℝ))]
    have hbd := sampleWithSelector_three_trials_approx G hk_pos hm_lt_k
      (fun cs τ ↦ canonicalEdgeSel G (cs τ)) (fun cs τ K hK ↦ canonicalEdgeSel_mem G (cs τ) K hK)
    dsimp only at hbd
    exact hbd.trans (by norm_num)

end SimultaneousProofs

end Papers.arxiv_2011_11706
