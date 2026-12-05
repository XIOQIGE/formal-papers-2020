module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.Deg2Rounding
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.MatchingHelpers
public import Papers.arxiv_2011_10014.MaximalMatchingDetCore
public import Papers.arxiv_2011_10014.MaximalMatchingDetLevel
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PushRelabel

import CslibFrontier.Foundations.Data.Nat.LogStar
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Bipartite Maximal Matching and Theorem 3.2 (`approxMVC:det`)

Assembles the deterministic `O(log n)`-bit `CONGEST` bipartite maximal-matching protocol
`detMaximalMatchingProtocol n c_id` running in `O((c_id + 4) * log^4 n)` rounds (without requiring
a bipartition as input) by repeating `8 * ⌈log₂(n + 2)⌉` outer iterations of:
1. `dyadicInitProtocol`: `1 + b`-round degree exchange and dyadic fractional matching,
2. `b` sequential bit-level rounding passes (`oneRoundLevelProtocol`), and
3. `matchRemoveProtocol`: 1-round matching commit and incident-edge deletion.

Wires `detMaximalMatchingProtocol` into `pushRelabelDet_spec` to establish **Theorem 3.2**
(`approxMVC:det`) of Faour–Kuhn (`arXiv:2011.10014`).

## Main definitions

* `Papers.arxiv_2011_10014.oneOuterIterRounds`, `oneOuterIterProtocol`: single outer iteration.
* `Papers.arxiv_2011_10014.detMaximalMatchingRounds`, `detMaximalMatchingProtocol`: deterministic
  `O((c_id + 4) * log^4 n)`-round `CONGEST` maximal matching on bipartite graphs.
* `Papers.arxiv_2011_10014.approxMVCDetK`, `approxMVCDetProtocol`, `approxMVCDetRounds`:
  parameterization, protocol, and round complexity for Theorem 3.2.

## Main results

* `Papers.arxiv_2011_10014.detMaximalMatchingRounds_le`: explicit bound
  `detMaximalMatchingRounds n c_id ≤ 14000 * (c_id + 4) * (Nat.clog 2 (n + 2)) ^ 4`.
* `Papers.arxiv_2011_10014.detMaximalMatching_spec`: exact deterministic maximal matching on any
  subgraph `H` of a bipartite graph `G`.
* `Papers.arxiv_2011_10014.approxMVC_det`: **Theorem 3.2 (`approxMVC:det`)**, computing a
  `(1 + ε)`-approximate minimum vertex cover of any subgraph `G'` of a diameter-`D` bipartite
  graph `G` in `O(D + (c_id + 4) * log^4 n / ε^3)` (hence `O(D + log^4 n / ε^8)`) deterministic
  `CONGEST` rounds.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Arithmetic Helpers -/

private theorem nat_bernoulli {q k : ℕ} (hk : k ≤ q) :
    (q - k) * q ^ k ≤ q * (q - 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have hq1 : 1 ≤ q := by omega
    have hstep : (q - (k + 1)) * q ≤ (q - k) * (q - 1) := by
      have hmul : (q - k) * (q - 1) + (q - k) = (q - k) * q := by
        calc (q - k) * (q - 1) + (q - k) = (q - k) * ((q - 1) + 1) := by ring
          _ = (q - k) * q := by rw [Nat.sub_add_cancel hq1]
      have hsub : (q - (k + 1)) * q + q = (q - k) * q := by
        have : q - (k + 1) + 1 = q - k := by omega
        calc (q - (k + 1)) * q + q = (q - (k + 1) + 1) * q := by ring
          _ = (q - k) * q := by rw [this]
      omega
    calc (q - (k + 1)) * q ^ (k + 1)
        = ((q - (k + 1)) * q) * q ^ k := by rw [Nat.pow_succ]; ring
      _ ≤ ((q - k) * (q - 1)) * q ^ k := Nat.mul_le_mul_right _ hstep
      _ = (q - 1) * ((q - k) * q ^ k) := by ring
      _ ≤ (q - 1) * (q * (q - 1) ^ k) := Nat.mul_le_mul_left _ h1
      _ = q * (q - 1) ^ (k + 1) := by rw [Nat.pow_succ]; ring

private theorem four_mul_bernoulli {b : ℕ} (hb : 1 ≤ b) :
    3 * (4 * b) ^ b ≤ 4 * (4 * b - 1) ^ b := by
  have h1 := nat_bernoulli (q := 4 * b) (k := b) (by omega)
  have hsub : 4 * b - b = 3 * b := by omega
  rw [hsub] at h1
  have hmul : b * (3 * (4 * b) ^ b) ≤ b * (4 * (4 * b - 1) ^ b) := by linarith
  exact Nat.le_of_mul_le_mul_left hmul hb

private theorem deg2RoundingRounds_pos (C q : ℕ) : 0 < deg2RoundingRounds C q := by
  rw [deg2RoundingRounds_eq, deg2BoundedMatchingRounds_eq]
  omega

private theorem logStar_pow_le (n c_id : ℕ) :
    Nat.logStar ((n + 2) ^ (c_id + 1)) ≤ (c_id + 1) * Nat.clog 2 (n + 2) + 1 := by
  set b := Nat.clog 2 (n + 2)
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hC_le : (n + 2) ^ (c_id + 1) ≤ 2 ^ ((c_id + 1) * b) :=
    pow_le_two_pow_mul_clog n (c_id + 1)
  have hpow_ge2 : 2 ≤ 2 ^ ((c_id + 1) * b) := by
    have h1 : 1 ≤ (c_id + 1) * b := Nat.mul_pos (by omega) hb
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ((c_id + 1) * b) := Nat.pow_le_pow_right (by decide) h1
  calc Nat.logStar ((n + 2) ^ (c_id + 1))
      ≤ Nat.logStar (2 ^ ((c_id + 1) * b)) := Nat.logStar_mono hC_le
    _ = Nat.logStar (Nat.clog 2 (2 ^ ((c_id + 1) * b))) + 1 := Nat.logStar_of_two_le hpow_ge2
    _ = Nat.logStar ((c_id + 1) * b) + 1 := by rw [Nat.clog_pow _ _ (by decide : 1 < 2)]
    _ ≤ (c_id + 1) * b + 1 := Nat.add_le_add_right (Nat.logStar_le_self _) 1

/-! ### Single Outer Iteration Protocol -/

/-- Round count of one outer iteration of the deterministic maximal-matching algorithm. -/
def oneOuterIterRounds (n c_id : ℕ) : ℕ :=
  let b := Nat.clog 2 (n + 2)
  let C := (n + 2) ^ (c_id + 1)
  let q := 4 * b
  (1 + b) + b * deg2RoundingRounds C q + 1

/-- One outer iteration `CONGEST` protocol: dyadic fractional matching + `b` bit-level rounding
passes + 1-round matching commit and incident-edge removal. -/
def oneOuterIterProtocol (n c_id : ℕ) :=
  let b := Nat.clog 2 (n + 2)
  let B := diameterApproxBandwidth n c_id
  let C := (n + 2) ^ (c_id + 1)
  let q := 4 * b
  let T_r := deg2RoundingRounds C q
  portSeq
    (portSeq (dyadicInitProtocol b B) (1 + b)
      (portRepeat T_r (portInitId (oneRoundLevelProtocol n c_id))))
    ((1 + b) + b * T_r)
    (matchRemoveProtocol b B)

private theorem portSeq_repeat_run_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B : ℕ} {I M O S₁ S₂ S₃ : Type}
    (P₁ : CongestProtocol B I S₁ M) (t₁ : ℕ)
    (P₂ : CongestProtocol B M S₂ M) {t₂ : ℕ} (ht₂ : 0 < t₂) (k : ℕ)
    (P₃ : CongestProtocol B M S₃ O) (t₃ : ℕ) (x : V → I) :
    (portSeq (portSeq P₁ t₁ (portRepeat t₂ (portInitId P₂))) (t₁ + k * t₂) P₃).run N x
        (t₁ + k * t₂ + t₃) =
      P₃.run N ((fun y ↦ P₂.run N y t₂)^[k] (P₁.run N x t₁)) t₃ := by
  funext u
  rw [portSeq_run]
  have h12 : (portSeq P₁ t₁ (portRepeat t₂ (portInitId P₂))).run N x (t₁ + k * t₂) =
      (fun y ↦ P₂.run N y t₂)^[k] (P₁.run N x t₁) := by
    funext w
    rw [portSeq_run]
    have hrep := portRepeat_run N ht₂ (portInitId P₂) (portInitId_init _) k (P₁.run N x t₁)
    have hfn : (fun y ↦ (portInitId P₂).run N y t₂) = fun y ↦ P₂.run N y t₂ := by
      funext y v; exact portInitId_run N P₂ y ht₂ v
    rw [hfn] at hrep
    exact congrFun hrep w
  rw [h12]

private theorem portLocal_repeat_run_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B : ℕ} {I M O S : Type}
    (f : ℕ → I → M) (m₀ : Fin (2 ^ B)) (P : CongestProtocol B M S M) {t : ℕ} (ht : 0 < t)
    (k : ℕ) (g : M → O) (x : V → I) :
    (portMapOutput g (portSeq (portLocal f m₀) 0 (portRepeat t (portInitId P)))).run N x (k * t) =
      fun u ↦ g (((fun y ↦ P.run N y t)^[k] (fun w ↦ f (G.degree w) (x w))) u) := by
  funext u
  rw [portMapOutput_run, show k * t = 0 + k * t by omega, portSeq_run]
  have hloc : (portLocal f m₀).run N x 0 = fun w ↦ f (G.degree w) (x w) :=
    funext fun w ↦ portLocal_run N f m₀ x 0 w
  rw [hloc]
  have hrep := portRepeat_run N ht (portInitId P) (portInitId_init _) k
    (fun w ↦ f (G.degree w) (x w))
  have hfn : (fun y ↦ (portInitId P).run N y t) = fun y ↦ P.run N y t := by
    funext y v; exact portInitId_run N P y ht v
  rw [hfn] at hrep
  exact congrArg g (congrFun hrep u)

private theorem oneOuterIter_run_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (n c_id : ℕ) (x : V → DetMMIterState) :
    (oneOuterIterProtocol n c_id).run N x (oneOuterIterRounds n c_id) =
      (matchRemoveProtocol (Nat.clog 2 (n + 2)) (diameterApproxBandwidth n c_id)).run N
        ((fun y ↦ (oneRoundLevelProtocol n c_id).run N y
            (deg2RoundingRounds ((n + 2) ^ (c_id + 1))
              (4 * Nat.clog 2 (n + 2))))^[Nat.clog 2 (n + 2)]
          ((dyadicInitProtocol (Nat.clog 2 (n + 2)) (diameterApproxBandwidth n c_id)).run N x
            (1 + Nat.clog 2 (n + 2)))) 1 := by
  unfold oneOuterIterProtocol oneOuterIterRounds
  exact portSeq_repeat_run_eq N (dyadicInitProtocol (Nat.clog 2 (n + 2))
      (diameterApproxBandwidth n c_id)) (1 + Nat.clog 2 (n + 2)) (oneRoundLevelProtocol n c_id)
    (deg2RoundingRounds_pos ((n + 2) ^ (c_id + 1)) (4 * Nat.clog 2 (n + 2)))
    (Nat.clog 2 (n + 2)) (matchRemoveProtocol (Nat.clog 2 (n + 2))
      (diameterApproxBandwidth n c_id)) 1 x

private theorem iterate_levels_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {b q : ℕ}
    (x : V → DetMMIterState) (r0 : V → RoundLevelState)
    (stepL : (V → RoundLevelState) → (V → RoundLevelState))
    (hr0_base : ∀ u, (r0 u).base = x u ∧ (r0 u).level = 0)
    (hr0_valsym : SymmPortWeight N (fun u ↦ (r0 u).val))
    (hr0_val0 : ∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = false → (r0 u).val p.val = 0)
    (hr0_ld : ∀ u, localLoad (G.degree u) (x u).activeEdge (r0 u).val ≤ 2 ^ b)
    (hstep : ∀ (k : ℕ), k < b → ∀ (y : V → RoundLevelState),
      (∀ u, (y u).base = x u ∧ (y u).wt = (r0 u).wt ∧ (y u).level = k) →
      SymmPortWeight N (fun u ↦ (y u).val) →
      (∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = false → (y u).val p.val = 0) →
      (∀ u (p : Fin (G.degree u)), 2 ^ k ∣ (y u).val p.val) →
      (∀ u, localLoad (G.degree u) (x u).activeEdge (y u).val ≤ 2 ^ b) →
      (∀ u, (stepL y u).base = (y u).base ∧ (stepL y u).wt = (y u).wt ∧
        (stepL y u).level = k + 1) ∧
      SymmPortWeight N (fun u ↦ (stepL y u).val) ∧
      (∀ u (p : Fin (G.degree u)), (y u).base.activeEdge p.val = false →
        (stepL y u).val p.val = 0) ∧
      (∀ u (p : Fin (G.degree u)), 2 ^ (k + 1) ∣ (stepL y u).val p.val) ∧
      (∀ u, localLoad (G.degree u) (y u).base.activeEdge (stepL y u).val ≤ 2 ^ b) ∧
      (q - 1) * roundPotential G y ≤ q * roundPotential G (stepL y))
    (k : ℕ) (hk : k ≤ b) :
    let rk := stepL^[k] r0
    (∀ u, (rk u).base = x u ∧ (rk u).wt = (r0 u).wt ∧ (rk u).level = k) ∧
    SymmPortWeight N (fun u ↦ (rk u).val) ∧
    (∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = false → (rk u).val p.val = 0) ∧
    (∀ u (p : Fin (G.degree u)), 2 ^ k ∣ (rk u).val p.val) ∧
    (∀ u, localLoad (G.degree u) (x u).activeEdge (rk u).val ≤ 2 ^ b) ∧
    (q - 1) ^ k * roundPotential G r0 ≤ q ^ k * roundPotential G rk := by
  induction k with
  | zero =>
    refine ⟨fun u ↦ ⟨(hr0_base u).1, rfl, (hr0_base u).2⟩, hr0_valsym, hr0_val0,
      fun _ _ ↦ by simp, hr0_ld, by simp⟩
  | succ k ih =>
    obtain ⟨hmeta_k, hvs_k, hv0_k, hdiv_k, hld_k, hphi_k⟩ := ih (by omega)
    obtain ⟨hmeta', hvs', hv0', hdiv', hld', hphi'⟩ :=
      hstep k (by omega) (stepL^[k] r0) hmeta_k hvs_k hv0_k hdiv_k hld_k
    dsimp only
    rw [Function.iterate_succ_apply']
    refine ⟨fun u ↦ ⟨(hmeta' u).1.trans (hmeta_k u).1, (hmeta' u).2.1.trans (hmeta_k u).2.1,
      (hmeta' u).2.2⟩, hvs',
      fun u p hf ↦ hv0' u p (by rw [(hmeta_k u).1]; exact hf), hdiv',
      fun u ↦ by have := hld' u; rwa [(hmeta_k u).1] at this, ?_⟩
    calc (q - 1) ^ (k + 1) * roundPotential G r0
        = (q - 1) * ((q - 1) ^ k * roundPotential G r0) := by rw [Nat.pow_succ]; ring
      _ ≤ (q - 1) * (q ^ k * roundPotential G (stepL^[k] r0)) := Nat.mul_le_mul_left _ hphi_k
      _ = q ^ k * ((q - 1) * roundPotential G (stepL^[k] r0)) := by ring
      _ ≤ q ^ k * (q * roundPotential G (stepL (stepL^[k] r0))) := Nat.mul_le_mul_left _ hphi'
      _ = q ^ (k + 1) * roundPotential G (stepL (stepL^[k] r0)) := by rw [Nat.pow_succ]; ring

private theorem iterate_outer_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {uid : V → ℕ} {H : G.Subgraph}
    (s0 : V → DetMMIterState) (stepO : (V → DetMMIterState) → (V → DetMMIterState))
    (h0 : DetMMInv N uid H s0)
    (hstep : ∀ y, DetMMInv N uid H y →
      DetMMInv N uid H (stepO y) ∧ 16 * dirActiveCount G (stepO y) ≤ 13 * dirActiveCount G y)
    (k : ℕ) :
    DetMMInv N uid H (stepO^[k] s0) ∧
      16 ^ k * dirActiveCount G (stepO^[k] s0) ≤ 13 ^ k * dirActiveCount G s0 := by
  induction k with
  | zero => exact ⟨h0, by simp⟩
  | succ k ih =>
    obtain ⟨hinv_k, hcnt_k⟩ := ih
    obtain ⟨hinv', hcnt'⟩ := hstep (stepO^[k] s0) hinv_k
    rw [Function.iterate_succ_apply']
    refine ⟨hinv', ?_⟩
    calc 16 ^ (k + 1) * dirActiveCount G (stepO (stepO^[k] s0))
        = 16 ^ k * (16 * dirActiveCount G (stepO (stepO^[k] s0))) := by rw [Nat.pow_succ]; ring
      _ ≤ 16 ^ k * (13 * dirActiveCount G (stepO^[k] s0)) := Nat.mul_le_mul_left _ hcnt'
      _ = 13 * (16 ^ k * dirActiveCount G (stepO^[k] s0)) := by ring
      _ ≤ 13 * (13 ^ k * dirActiveCount G s0) := Nat.mul_le_mul_left 13 hcnt_k
      _ = 13 ^ (k + 1) * dirActiveCount G s0 := by rw [Nat.pow_succ]; ring

private theorem oneOuterIter_combine {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {b : ℕ} (hb_pos : 1 ≤ b)
    {uid : V → ℕ} {H : G.Subgraph} (x : V → DetMMIterState) (hinv : DetMMInv N uid H x)
    (r0 : V → RoundLevelState)
    (stepL : (V → RoundLevelState) → (V → RoundLevelState))
    (rem : (V → RoundLevelState) → (V → DetMMIterState))
    (hr0_base : ∀ u, (r0 u).base = x u ∧ (r0 u).level = 0)
    (hr0_wteq : ∀ u (p : Fin (G.degree u)), (r0 u).wt p.val =
      if (x u).activeEdge p.val then
        activeDeg (G.degree u) (x u).activeEdge +
          activeDeg (G.degree ((N.port u).symm p).1) (x ((N.port u).symm p).1).activeEdge
      else 0)
    (hr0_valsym : SymmPortWeight N (fun u ↦ (r0 u).val))
    (hr0_val0 : ∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = false → (r0 u).val p.val = 0)
    (hr0_ld : ∀ u, localLoad (G.degree u) (x u).activeEdge (r0 u).val ≤ 2 ^ b)
    (hr0_phi : 2 ^ b * dirActiveCount G x ≤ 2 * roundPotential G r0)
    (hstep : ∀ (k : ℕ), k < b → ∀ (y : V → RoundLevelState),
      (∀ u, (y u).base = x u ∧ (y u).wt = (r0 u).wt ∧ (y u).level = k) →
      SymmPortWeight N (fun u ↦ (y u).val) →
      (∀ u (p : Fin (G.degree u)), (x u).activeEdge p.val = false → (y u).val p.val = 0) →
      (∀ u (p : Fin (G.degree u)), 2 ^ k ∣ (y u).val p.val) →
      (∀ u, localLoad (G.degree u) (x u).activeEdge (y u).val ≤ 2 ^ b) →
      (∀ u, (stepL y u).base = (y u).base ∧ (stepL y u).wt = (y u).wt ∧
        (stepL y u).level = k + 1) ∧
      SymmPortWeight N (fun u ↦ (stepL y u).val) ∧
      (∀ u (p : Fin (G.degree u)), (y u).base.activeEdge p.val = false →
        (stepL y u).val p.val = 0) ∧
      (∀ u (p : Fin (G.degree u)), 2 ^ (k + 1) ∣ (stepL y u).val p.val) ∧
      (∀ u, localLoad (G.degree u) (y u).base.activeEdge (stepL y u).val ≤ 2 ^ b) ∧
      (4 * b - 1) * roundPotential G y ≤ 4 * b * roundPotential G (stepL y))
    (hrem_fn : ∀ (rb : V → RoundLevelState),
      DetMMInv N uid H (fun u ↦ (rb u).base) →
      (∀ u (p : Fin (G.degree u)), (rb u).wt p.val =
        if (rb u).base.activeEdge p.val then
          activeDeg (G.degree u) (rb u).base.activeEdge +
            activeDeg (G.degree ((N.port u).symm p).1)
              (rb ((N.port u).symm p).1).base.activeEdge
        else 0) →
      SymmPortWeight N (fun u ↦ (rb u).val) →
      (∀ u (p : Fin (G.degree u)), (rb u).base.activeEdge p.val = false → (rb u).val p.val = 0) →
      (∀ u (p : Fin (G.degree u)), 2 ^ b ∣ (rb u).val p.val) →
      (∀ u, localLoad (G.degree u) (rb u).base.activeEdge (rb u).val ≤ 2 ^ b) →
      3 * 2 ^ b * dirActiveCount G (fun u ↦ (rb u).base) ≤ 8 * roundPotential G rb →
      DetMMInv N uid H (rem rb) ∧
        16 * dirActiveCount G (rem rb) ≤ 13 * dirActiveCount G (fun u ↦ (rb u).base)) :
    DetMMInv N uid H (rem (stepL^[b] r0)) ∧
      16 * dirActiveCount G (rem (stepL^[b] r0)) ≤ 13 * dirActiveCount G x := by
  obtain ⟨hmeta_b, hvs_b, hv0_b, hdiv_b, hld_b, hphi_b⟩ :=
    iterate_levels_bound N (b := b) (q := 4 * b) x r0 stepL
      hr0_base hr0_valsym hr0_val0 hr0_ld hstep b le_rfl
  set rb := stepL^[b] r0
  have hbase_eq : (fun u ↦ (rb u).base) = x := funext fun u ↦ (hmeta_b u).1
  have hphi_lb : 3 * 2 ^ b * dirActiveCount G (fun u ↦ (rb u).base) ≤ 8 * roundPotential G rb := by
    rw [hbase_eq]
    have hbern : 3 * (4 * b) ^ b ≤ 4 * (4 * b - 1) ^ b := four_mul_bernoulli hb_pos
    have hmul : (4 * b) ^ b * (3 * 2 ^ b * dirActiveCount G x) ≤
        (4 * b) ^ b * (8 * roundPotential G rb) := by
      calc (4 * b) ^ b * (3 * 2 ^ b * dirActiveCount G x)
          = (3 * (4 * b) ^ b) * (2 ^ b * dirActiveCount G x) := by ring
        _ ≤ (4 * (4 * b - 1) ^ b) * (2 * roundPotential G r0) :=
            Nat.mul_le_mul hbern hr0_phi
        _ = 8 * ((4 * b - 1) ^ b * roundPotential G r0) := by ring
        _ ≤ 8 * ((4 * b) ^ b * roundPotential G rb) := Nat.mul_le_mul_left 8 hphi_b
        _ = (4 * b) ^ b * (8 * roundPotential G rb) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  have hrem := hrem_fn rb (by rwa [hbase_eq])
    (fun u p ↦ by rw [(hmeta_b u).2.1, (hmeta_b u).1, (hmeta_b _).1]; exact hr0_wteq u p)
    hvs_b (fun u p hf ↦ hv0_b u p (by rwa [(hmeta_b u).1] at hf)) hdiv_b
    (fun u ↦ by rw [(hmeta_b u).1]; exact hld_b u) hphi_lb
  rwa [hbase_eq] at hrem

/-- Specification of one outer iteration: preserves `DetMMInv` and shrinks the number of active
directed edges by at least a factor `13 / 16`. -/
theorem oneOuterIter_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V ≤ n)
    (hbip : G.IsBipartite) {uid : V → ℕ} (huid_inj : Function.Injective uid)
    (huid_lt : ∀ u, uid u < (n + 2) ^ c_id)
    {H : G.Subgraph} (x : V → DetMMIterState) (hinv : DetMMInv N uid H x) :
    let out := (oneOuterIterProtocol n c_id).run N x (oneOuterIterRounds n c_id)
    DetMMInv N uid H out ∧ 16 * dirActiveCount G out ≤ 13 * dirActiveCount G x := by
  dsimp only
  rw [oneOuterIter_run_eq N n c_id x]
  have hb_pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hB_pos : 1 ≤ diameterApproxBandwidth n c_id := pr_bandwidth_pos n c_id
  have hnb : n < 2 ^ Nat.clog 2 (n + 2) := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (n + 2); omega
  have hnB : n < 2 ^ diameterApproxBandwidth n c_id := by
    have hle : Nat.clog 2 (n + 2) ≤ diameterApproxBandwidth n c_id := by
      rw [diameterApproxBandwidth_eq]; nlinarith
    exact lt_of_lt_of_le hnb (Nat.pow_le_pow_right (by decide) hle)
  have hdy := dyadicInit_spec N hcard hB_pos hnB hnb x hinv.2.2.1
  exact oneOuterIter_combine N hb_pos x hinv _ _ _
    hdy.1 hdy.2.2.1 hdy.2.2.2.2.1 hdy.2.2.2.2.2.1 hdy.2.2.2.2.2.2.1 hdy.2.2.2.2.2.2.2
    (fun k hk y hmeta_k hvs_k hv0_k hdiv_k hld_k ↦
      oneRoundLevel_spec N hn hcard hbip huid_inj huid_lt hk y
        (fun u ↦ by rw [(hmeta_k u).1]; exact hinv.1 u)
        (fun u ↦ by rw [(hmeta_k u).1]; exact hinv.2.1 u)
        (fun u ↦ (hmeta_k u).2.2)
        (by
          have : (fun u ↦ (y u).base.activeEdge) = fun u ↦ (x u).activeEdge :=
            funext fun u ↦ congrArg DetMMIterState.activeEdge (hmeta_k u).1
          rw [this]; exact hinv.2.2.1)
        (by
          have : (fun u ↦ (y u).wt) = fun u ↦
              ((dyadicInitProtocol (Nat.clog 2 (n + 2)) (diameterApproxBandwidth n c_id)).run N x
                (1 + Nat.clog 2 (n + 2)) u).wt := funext fun u ↦ (hmeta_k u).2.1
          rw [this]; exact hdy.2.1)
        (fun u p ↦ by rw [(hmeta_k u).2.1]; exact hdy.2.2.2.1 u p)
        hvs_k
        (fun u p hf ↦ hv0_k u p (by rwa [(hmeta_k u).1] at hf))
        hdiv_k
        (fun u ↦ by rw [(hmeta_k u).1]; exact hld_k u))
    (fun rb ↦ matchRemove_spec N hB_pos rb)

/-! ### Full Deterministic Maximal Matching Protocol (`detMaximalMatchingProtocol`) -/

/-- Total `B`-bit `CONGEST` round count of `detMaximalMatchingProtocol n c_id`. -/
def detMaximalMatchingRounds (n c_id : ℕ) : ℕ :=
  8 * Nat.clog 2 (n + 2) * oneOuterIterRounds n c_id

/-- Deterministic `O((c_id + 4) * log^4 n)`-round `CONGEST` maximal-matching protocol on any
subgraph `H` of a bipartite graph `G` (no bipartition input required). -/
def detMaximalMatchingProtocol (n c_id : ℕ) :=
  let B := diameterApproxBandwidth n c_id
  let T_iter := oneOuterIterRounds n c_id
  portMapOutput DetMMIterState.matchedPort
    (portSeq (portLocal mkDetMMInit (⟨0, Nat.two_pow_pos B⟩ : Fin (2 ^ B))) 0
      (portRepeat T_iter (portInitId (oneOuterIterProtocol n c_id))))

/-- Explicit `O((c_id + 4) * log^4 n)` upper bound on `detMaximalMatchingRounds n c_id`. -/
theorem detMaximalMatchingRounds_le (n c_id : ℕ) :
    detMaximalMatchingRounds n c_id ≤ 14000 * (c_id + 4) * (Nat.clog 2 (n + 2)) ^ 4 := by
  dsimp only [detMaximalMatchingRounds, oneOuterIterRounds]
  set b := Nat.clog 2 (n + 2)
  set C := (n + 2) ^ (c_id + 1)
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hls : Nat.logStar C ≤ (c_id + 1) * b + 1 := logStar_pow_le n c_id
  have h34 : 34 + Nat.logStar C ≤ 10 * (c_id + 4) * b := by
    have h1 : 34 + ((c_id + 1) * b + 1) = c_id * b + b + 35 := by ring
    have h2 : 10 * (c_id + 4) * b = 10 * c_id * b + 40 * b := by ring
    have h3 : 35 ≤ 35 * b := by nlinarith
    nlinarith
  have htr : deg2RoundingRounds C (4 * b) ≤ 1640 * (c_id + 4) * b ^ 2 := by
    have h1 := deg2RoundingRounds_le C (q := 4 * b) (by omega)
    have h2 : 41 * (4 * b) * (34 + Nat.logStar C) ≤ 41 * (4 * b) * (10 * (c_id + 4) * b) :=
      Nat.mul_le_mul_left _ h34
    calc deg2RoundingRounds C (4 * b)
        ≤ 41 * (4 * b) * (34 + Nat.logStar C) := h1
      _ ≤ 41 * (4 * b) * (10 * (c_id + 4) * b) := h2
      _ = 1640 * (c_id + 4) * b ^ 2 := by ring
  have hiter : (1 + b) + b * deg2RoundingRounds C (4 * b) + 1 ≤ 1642 * (c_id + 4) * b ^ 3 := by
    have h1 : b * deg2RoundingRounds C (4 * b) ≤ b * (1640 * (c_id + 4) * b ^ 2) :=
      Nat.mul_le_mul_left b htr
    have h2 : 1 + b + 1 ≤ 2 * (c_id + 4) * b ^ 3 := by
      have hb3 : b ≤ b ^ 3 := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ 3 := Nat.pow_le_pow_right hb (by decide)
      nlinarith
    have h3 : b * (1640 * (c_id + 4) * b ^ 2) = 1640 * (c_id + 4) * b ^ 3 := by ring
    nlinarith
  calc 8 * b * ((1 + b) + b * deg2RoundingRounds C (4 * b) + 1)
      ≤ 8 * b * (1642 * (c_id + 4) * b ^ 3) := Nat.mul_le_mul_left _ hiter
    _ = 13136 * (c_id + 4) * b ^ 4 := by ring
    _ ≤ 14000 * (c_id + 4) * b ^ 4 := by nlinarith [Nat.pow_pos (a := b) (n := 4) (by omega)]

private theorem detMaximalMatching_run_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (n c_id : ℕ) (x : V → LocalSubgraphInput) :
    (detMaximalMatchingProtocol n c_id).run N x (detMaximalMatchingRounds n c_id) =
      fun u ↦ (((fun y ↦ (oneOuterIterProtocol n c_id).run N y (oneOuterIterRounds n c_id))^[
          8 * Nat.clog 2 (n + 2)] (fun w ↦ mkDetMMInit (G.degree w) (x w))) u).matchedPort := by
  unfold detMaximalMatchingProtocol detMaximalMatchingRounds
  have hT_pos : 0 < oneOuterIterRounds n c_id := by unfold oneOuterIterRounds; dsimp only; omega
  exact portLocal_repeat_run_eq N mkDetMMInit
    (⟨0, Nat.two_pow_pos (diameterApproxBandwidth n c_id)⟩ :
      Fin (2 ^ diameterApproxBandwidth n c_id))
    (oneOuterIterProtocol n c_id) hT_pos (8 * Nat.clog 2 (n + 2)) DetMMIterState.matchedPort x

/-- **Deterministic Maximal Matching Specification**: on any `n`-vertex bipartite graph `(G, N)`
with valid `O(log n)`-bit IDs and any subgraph `H`, `detMaximalMatchingProtocol n c_id` computes a
valid maximal port matching of `H` in `detMaximalMatchingRounds n c_id` `CONGEST` rounds. -/
theorem detMaximalMatching_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id : ℕ} (hcard : Fintype.card V ≤ n)
    (hbip : G.IsBipartite) {uid : V → ℕ} (huid_inj : Function.Injective uid)
    (huid_lt : ∀ u, uid u < (n + 2) ^ c_id) (H : G.Subgraph) :
    IsMaximalPortMatching N H
      ((detMaximalMatchingProtocol n c_id).run N (mkLocalSubgraphInput N uid H)
        (detMaximalMatchingRounds n c_id)) := by
  classical
  by_cases hn : n = 0
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_le_zero (hn ▸ hcard))
    exact ⟨fun u ↦ hemp.elim u, fun u ↦ hemp.elim u⟩
  · have hn1 : 1 ≤ n := by omega
    set b := Nat.clog 2 (n + 2)
    set T_iter := oneOuterIterRounds n c_id
    set K := 8 * b
    rw [detMaximalMatching_run_eq N n c_id (mkLocalSubgraphInput N uid H)]
    let s0 : V → DetMMIterState := fun u ↦
      mkDetMMInit (G.degree u) (mkLocalSubgraphInput N uid H u)
    obtain ⟨hinv_K, hcnt_K⟩ := iterate_outer_bound N s0
      (fun y ↦ (oneOuterIterProtocol n c_id).run N y T_iter)
      (mkDetMMInit_inv N uid H)
      (fun y hy ↦ oneOuterIter_spec N hn1 hcard hbip huid_inj huid_lt y hy) K
    set sK := (fun y ↦ (oneOuterIterProtocol n c_id).run N y T_iter)^[K] s0
    have hs0_lt : dirActiveCount G s0 < 4 ^ b := by
      have hle_n2 : dirActiveCount G s0 ≤ n * n := by
        calc dirActiveCount G s0
            ≤ ∑ u : V, G.degree u := Finset.sum_le_sum fun u _ ↦ by
              calc activeDeg (G.degree u) (s0 u).activeEdge
                  ≤ ∑ _p : Fin (G.degree u), 1 :=
                    Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
                _ = G.degree u := by simp
          _ ≤ ∑ _u : V, n := Finset.sum_le_sum fun u _ ↦ by
              rw [← SimpleGraph.card_neighborSet_eq_degree]
              exact (Fintype.card_subtype_le _).trans hcard
          _ = Fintype.card V * n := by simp
          _ ≤ n * n := Nat.mul_le_mul_right n hcard
      have hnb : n < 2 ^ b := by
        have : n + 2 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (n + 2); omega
      calc dirActiveCount G s0 ≤ n * n := hle_n2
        _ < 2 ^ b * 2 ^ b := Nat.mul_lt_mul'' hnb hnb
        _ = 4 ^ b := by rw [← Nat.mul_pow]
    have hpow_cmp : 4 ^ b * 13 ^ K ≤ 16 ^ K := by
      have hbase : 2 * 13 ^ 4 ≤ 16 ^ 4 := by decide
      calc 4 ^ b * 13 ^ K
          = (2 ^ 2) ^ b * 13 ^ (4 * (2 * b)) := by dsimp only [K]; ring_nf
        _ = 2 ^ (2 * b) * (13 ^ 4) ^ (2 * b) := by rw [← pow_mul 2 2 b, pow_mul 13 4 (2 * b)]
        _ = (2 * 13 ^ 4) ^ (2 * b) := (Nat.mul_pow _ _ _).symm
        _ ≤ (16 ^ 4) ^ (2 * b) := Nat.pow_le_pow_left hbase (2 * b)
        _ = 16 ^ K := by rw [← pow_mul]; dsimp only [K]; ring_nf
    have hzero : dirActiveCount G sK = 0 := by
      have hlt : 16 ^ K * dirActiveCount G sK < 16 ^ K := by
        calc 16 ^ K * dirActiveCount G sK
            ≤ 13 ^ K * dirActiveCount G s0 := hcnt_K
          _ < 13 ^ K * 4 ^ b := Nat.mul_lt_mul_of_pos_left hs0_lt (Nat.pow_pos (by decide))
          _ = 4 ^ b * 13 ^ K := Nat.mul_comm _ _
          _ ≤ 16 ^ K := hpow_cmp
      by_contra hne
      have h1 : 1 ≤ dirActiveCount G sK := Nat.pos_of_ne_zero hne
      have h2 : 16 ^ K ≤ 16 ^ K * dirActiveCount G sK :=
        Nat.le_mul_of_pos_right _ h1
      omega
    have hno_act : ∀ u (p : Fin (G.degree u)), (sK u).activeEdge p.val = false := by
      intro u p
      by_contra ht
      have htrue : (sK u).activeEdge p.val = true := Bool.eq_true_of_not_eq_false ht
      have hpos_u : 1 ≤ activeDeg (G.degree u) (sK u).activeEdge := by
        have h1 := Finset.single_le_sum
          (f := fun q : Fin (G.degree u) ↦ if (sK u).activeEdge q.val then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        rwa [ite_eq_left htrue] at h1
      have hpos_tot : 1 ≤ dirActiveCount G sK := by
        have h1 := Finset.single_le_sum
          (f := fun w : V ↦ activeDeg (G.degree w) (sK w).activeEdge)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
        rw [dirActiveCount_eq_sum]
        exact le_trans hpos_u h1
      omega
    refine ⟨hinv_K.2.2.2.2.1, fun u v huv ↦ ?_⟩
    by_contra hboth
    push Not at hboth
    have hu : (sK u).matchedPort = none := Option.not_isSome_iff_eq_none.1 hboth.1
    have hv : (sK v).matchedPort = none := Option.not_isSome_iff_eq_none.1 hboth.2
    let p : Fin (G.degree u) := N.port u ⟨v, H.adj_sub huv⟩
    have hp_v : ((N.port u).symm p).1 = v := by simp [p, Equiv.symm_apply_apply]
    have hact := hinv_K.2.2.2.2.2.2 u p (hp_v.symm ▸ huv) hu (hp_v.symm ▸ hv)
    rw [hno_act u p] at hact
    cases hact

/-! ### Theorem 3.2 (`approxMVC:det`) -/

/-- Parameter `k = max 2 (⌈2 / ε⌉ + 1) ≥ 2` giving `1 + 2 / (k - 1) ≤ 1 + ε` for `ε > 0`. -/
noncomputable abbrev approxMVCDetK (ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (2 / ε) + 1)

/-- Deterministic `CONGEST` protocol for Theorem 3.2 (`approxMVC:det`), obtained by plugging
`detMaximalMatchingProtocol` into `pushRelabelDetProtocol`. -/
noncomputable def approxMVCDetProtocol (n c_id D : ℕ) (ε : ℝ) :=
  let k := approxMVCDetK ε
  let T_mm := detMaximalMatchingRounds n c_id
  let MM := portComapInput (fun p : LocalSubgraphInput × Bool ↦ p.1)
    (detMaximalMatchingProtocol n c_id)
  pushRelabelDetProtocol n c_id D k T_mm (le_max_left 2 _) MM

/-- Exact round count of `approxMVCDetProtocol`. -/
noncomputable abbrev approxMVCDetRounds (n c_id D : ℕ) (ε : ℝ) : ℕ :=
  let D' := min D n
  let k' := min (approxMVCDetK ε) (n + 2)
  let T_mm := detMaximalMatchingRounds n c_id
  D' + (k' + k' ^ 3) * (1 + T_mm + 1) + ((D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1)

/-- Round-complexity upper bound for `approxMVCDetProtocol`. -/
theorem approxMVCDetRounds_le (n c_id D : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (approxMVCDetRounds n c_id D ε : ℝ) ≤ 5 * (D : ℝ) +
      1000000 * ((c_id + 4 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ^ 4 / ε ^ 3 := by
  let k := approxMVCDetK ε
  let T_mm := detMaximalMatchingRounds n c_id
  let T := approxMVCDetRounds n c_id D ε
  set D' := min D n
  set k' := min k (n + 2)
  set L := Nat.clog 2 (n + 2)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hD'_le : (D' : ℝ) ≤ (D : ℝ) := by exact_mod_cast min_le_left D n
  have hk_eq : k = Nat.ceil (2 / ε) + 1 := by
    have hpos : 1 ≤ Nat.ceil (2 / ε) := Nat.ceil_pos.2 (by positivity)
    exact Nat.max_eq_right (by omega)
  have hk_le : (k : ℝ) ≤ 4 / ε := by
    have hceil : (Nat.ceil (2 / ε) : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (k : ℝ) = (Nat.ceil (2 / ε) : ℝ) + 1 := by rw [hk_eq]; push_cast; rfl
    have h2 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h4 : 2 / ε + 2 ≤ 4 / ε := by rw [show 4 / ε = 2 / ε + 2 / ε by ring]; linarith
    linarith
  have hk'_le : (k' : ℝ) ≤ 4 / ε :=
    ((Nat.cast_le (α := ℝ)).2 (min_le_left k (n + 2))).trans hk_le
  have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
  have hε_pow : ε ^ 2 ≤ 1 := by nlinarith
  have hinv_le : 1 / ε ≤ 1 / ε ^ 3 := by
    rw [div_le_div_iff₀ hε0 (pow_pos hε0 3)]; nlinarith
  have hk'_cub : (k' : ℝ) ^ 3 ≤ 64 / ε ^ 3 := by
    calc (k' : ℝ) ^ 3 ≤ (4 / ε) ^ 3 := pow_le_pow_left₀ hk'_nn hk'_le 3
      _ = 64 / ε ^ 3 := by ring
  have hk'_le_cub : (k' : ℝ) ≤ 4 / ε ^ 3 := by
    calc (k' : ℝ) ≤ 4 / ε := hk'_le
      _ = 4 * (1 / ε) := by ring
      _ ≤ 4 * (1 / ε ^ 3) := by linarith
      _ = 4 / ε ^ 3 := by ring
  have hT_eq : (T : ℝ) ≤ 5 * (D' : ℝ) +
      ((k' : ℝ) + (k' : ℝ) ^ 3) * ((T_mm : ℝ) + 2) + (k' : ℝ) ^ 3 + (k' : ℝ) := by
    have hnat : T ≤ 5 * D' + (k' + k' ^ 3) * (T_mm + 2) + k' ^ 3 + k' := by
      change D' + (k' + k' ^ 3) * (1 + T_mm + 1) +
          ((D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1) ≤ _
      have h1 : 1 + T_mm + 1 = T_mm + 2 := by omega
      have hk'_pos : 1 ≤ k' := by
        have : 2 ≤ k := le_max_left 2 _
        dsimp only [k']; omega
      rw [h1]; omega
    exact_mod_cast hnat
  have hCL4 : 1 ≤ (c_id + 4) * L ^ 4 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hTmm_le : (T_mm : ℝ) + 2 ≤ 14002 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 := by
    have h1 : T_mm ≤ 14000 * (c_id + 4) * L ^ 4 := detMaximalMatchingRounds_le n c_id
    have h2 : T_mm + 2 ≤ 14002 * (c_id + 4) * L ^ 4 := by
      calc T_mm + 2 ≤ 14000 * (c_id + 4) * L ^ 4 + 2 * ((c_id + 4) * L ^ 4) := by omega
        _ = 14002 * (c_id + 4) * L ^ 4 := by ring
    exact_mod_cast h2
  have h1_le_CL4 : (1 : ℝ) ≤ ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 := by exact_mod_cast hCL4
  calc (T : ℝ)
      ≤ 5 * (D' : ℝ) + ((k' : ℝ) + (k' : ℝ) ^ 3) * ((T_mm : ℝ) + 2) +
          (k' : ℝ) ^ 3 + (k' : ℝ) := hT_eq
    _ ≤ 5 * (D : ℝ) + (4 / ε ^ 3 + 64 / ε ^ 3) * (14002 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4) +
          64 / ε ^ 3 + 4 / ε ^ 3 := by
        have hmul : ((k' : ℝ) + (k' : ℝ) ^ 3) * ((T_mm : ℝ) + 2) ≤
            (4 / ε ^ 3 + 64 / ε ^ 3) * (14002 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4) :=
          mul_le_mul (by linarith) hTmm_le (by positivity) (by positivity)
        linarith
    _ = 5 * (D : ℝ) + 952136 * (((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3) +
          68 * (1 / ε ^ 3) := by ring
    _ ≤ 5 * (D : ℝ) + 952136 * (((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3) +
          68 * (((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3) := by
        have : 1 / ε ^ 3 ≤ ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3 := by
          rw [div_le_div_iff_of_pos_right (pow_pos hε0 3)]; exact h1_le_CL4
        linarith
    _ ≤ 5 * (D : ℝ) + 1000000 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3 := by
        have hnn : 0 ≤ ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3 := by positivity
        have hr : 1000000 * ((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3 =
            1000000 * (((c_id + 4 : ℕ) : ℝ) * (L : ℝ) ^ 4 / ε ^ 3) := by ring
        rw [hr]; linarith

/-- Specification of `approxMVCDetProtocol` on any connected bipartite graph with at most `n`
vertices and injective IDs below `(n + 2) ^ c_id` (used on cluster subgraphs in Lemma 4.1). -/
theorem approxMVC_det_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id D : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hcard : Fintype.card V ≤ n) (hconn : G.Connected) (hdiam : G.diam ≤ D)
    (hbip : G.IsBipartite) {uid : V → ℕ} (huid_inj : Function.Injective uid)
    (huid_lt : ∀ u, uid u < (n + 2) ^ c_id) (G' : G.Subgraph) :
    let C : Finset V := Finset.univ.filter fun u ↦
      (approxMVCDetProtocol n c_id D ε).run N (mkLocalSubgraphInput N uid G')
        (approxMVCDetRounds n c_id D ε) u = true
    IsApproxMVC G'.spanningCoe (1 + ε) C ∧ ∀ u ∈ C, u ∈ G'.verts := by
  let k := approxMVCDetK ε
  let T_mm := detMaximalMatchingRounds n c_id
  let MM := portComapInput (fun p : LocalSubgraphInput × Bool ↦ p.1)
    (detMaximalMatchingProtocol n c_id)
  have hMM : ∀ (H : G.Subgraph) (side : V → Bool), (∀ u v, H.Adj u v → side u ≠ side v) →
      IsMaximalPortMatching N H
        (MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm) := by
    intro H side _
    have heq : MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm =
        (detMaximalMatchingProtocol n c_id).run N (mkLocalSubgraphInput N uid H) T_mm :=
      funext fun u ↦ portComapInput_run N Prod.fst _ _ T_mm u
    rw [heq]
    exact detMaximalMatching_spec N hcard hbip huid_inj huid_lt H
  have hPR := pushRelabelDet_spec N (le_max_left 2 (Nat.ceil (2 / ε) + 1)) MM
    hcard hconn hdiam hbip huid_inj huid_lt hMM G'
  refine ⟨⟨hPR.1.1, hPR.1.2.trans ?_⟩, hPR.2⟩
  have hratio : 1 + 2 / ((k - 1 : ℕ) : ℝ) ≤ 1 + ε := by
    have hk_eq : k = Nat.ceil (2 / ε) + 1 := by
      have hpos : 1 ≤ Nat.ceil (2 / ε) := Nat.ceil_pos.2 (by positivity)
      exact Nat.max_eq_right (by omega)
    have hk1 : ((k - 1 : ℕ) : ℝ) = (Nat.ceil (2 / ε) : ℝ) := by rw [hk_eq]; simp
    rw [hk1]
    have hceil_ge : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil (2 / ε)
    have hceil_pos : (0 : ℝ) < (Nat.ceil (2 / ε) : ℝ) := lt_of_lt_of_le (by positivity) hceil_ge
    have hdiv : 2 / (Nat.ceil (2 / ε) : ℝ) ≤ ε := by
      rw [div_le_iff₀ hceil_pos]
      have := (div_le_iff₀ hε0).1 hceil_ge
      linarith
    linarith
  exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)

/-- **Theorem 3.2 (`approxMVC:det`)** (Faour–Kuhn 2020):
Let `G = (V, E)` be a connected `n`-node bipartite graph of diameter at most `D`, and let
`G' = (V', E')` be any subgraph of `G`. For any `ε ∈ (0, 1]`, there exists a deterministic
`O(log n)`-bit `CONGEST` protocol running in `O(D + (c_id + 4) * log^4 n / ε^3)` rounds
(hence `O(D + log^4 n / ε^8)`, explicitly `≤ 5 * D + 1000000 * (c_id + 4) * clog₂(n+2)^4 / ε^3`)
that computes a `(1 + ε)`-approximate minimum vertex cover of `G'` contained in `G'.verts`. -/
theorem approxMVC_det (n c_id D : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (B : ℕ) (S : Type) (P : CongestProtocol B LocalSubgraphInput S Bool) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      (T : ℝ) ≤ 5 * (D : ℝ) +
        1000000 * ((c_id + 4 : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ^ 4 / ε ^ 3 ∧
      ∀ {V : Type} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [G.LocallyFinite] (N : PortNumbering G)
        (_hconn : G.Connected) (_hdiam : G.diam ≤ D) (_hbip : G.IsBipartite)
        (uid : V → ℕ) (_huid : ValidIDs c_id uid) (G' : G.Subgraph),
        let C : Finset V := Finset.univ.filter fun u ↦
          P.run N (mkLocalSubgraphInput N uid G') T u = true
        IsApproxMVC G'.spanningCoe (1 + ε) C ∧ ∀ u ∈ C, u ∈ G'.verts :=
  ⟨diameterApproxBandwidth n c_id, _, approxMVCDetProtocol n c_id D ε,
    approxMVCDetRounds n c_id D ε, le_rfl, approxMVCDetRounds_le n c_id D hε0 hε1,
    fun hcard _ _ N hconn hdiam hbip uid huid G' ↦
      approxMVC_det_of_le N hε0 (le_of_eq hcard) hconn hdiam hbip huid.1
        (fun u ↦ by simpa only [← hcard] using huid.2 u) G'⟩

end Papers.arxiv_2011_10014
