module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Komatsu, Norio Konno, Iwao Sato, "A
   Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk
   on A Graph", arXiv:2012.09619, https://arxiv.org/abs/2012.09619v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.HashimotoMatrix
public import PaperLib.Combinatorics.SpectralGraph.IharaZeta
public import Papers.arxiv_2012_09619.WeightedZeta

/-!
# Full Ihara–Selberg Euler Product and Unrestricted Hashimoto–Bass Formula (Theorem 1)

Completes Section 2.1 (Theorem 1, Hashimoto–Bass) of Komatsu, Konno, and Sato (`arXiv:2012.09619`)
by bridging the paper's `DartWalk`-based cycle definitions and `edgeMatrix` in
`Papers.arxiv_2012_09619.WeightedZeta` with the canonical `SimpleGraph.hashimotoMatrix`,
`SimpleGraph.PrimeReducedCycleClass`, formal Ihara–Selberg power series, and complex Euler product
convergence theorems in `PaperLib.Combinatorics.SpectralGraph.{HashimotoMatrix,IharaZeta}`.
All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_09619.edgeMatrix_eq_hashimotoMatrix`: identifies `edgeMatrix G` with the
  canonical `G.hashimotoMatrix R` over any ring `R`.
- `Papers.arxiv_2012_09619.three_le_length_of_isReducedCycle`: every reduced cycle in a simple
  graph has length at least `3`.
- `Papers.arxiv_2012_09619.primeReducedCycleClassEquiv`,
  `Papers.arxiv_2012_09619.length_primeReducedCycleClassEquiv`: explicit length-preserving
  bijection `PrimeReducedCycleClass G ≃ G.PrimeReducedCycleClass`.
- `Papers.arxiv_2012_09619.thm_ihara_euler_product_reciprocal_canonical`,
  `Papers.arxiv_2012_09619.thm_ihara_euler_product_reciprocal`,
  `Papers.arxiv_2012_09619.thm_ihara_euler_product`: unconditional complex Euler product
  convergence (`HasProd`) for `∏_{[C]} (1 - u^{|C|}) = det(I - u(B - J₀))` and its reciprocal
  in the disk `‖u‖ * Fintype.card G.Dart < 1`.
- `Papers.arxiv_2012_09619.thm_ihara_bass_zpow`,
  `Papers.arxiv_2012_09619.thm_ihara_bass_field`,
  `Papers.arxiv_2012_09619.thm_ihara_euler_product_bass`,
  `Papers.arxiv_2012_09619.ihara_bass_field_completeGraph_fin_two`: unrestricted Hashimoto–Bass
  determinant formulas with integer exponent `|E(G)| - |V(G)|` (covering trees and forests) and
  the combined Euler-product–Bass chain of Theorem 1.
- `Papers.arxiv_2012_09619.thm_ihara_power_series`: formal power series identity
  `ζ_G(X) * det(I - X(B - J₀)) = 1` over any commutative ring `R`.

## Source correspondence

Corresponds to Section 2.1 (`\subsection{Zeta functions of graphs}`, lines 166–215) of
`main.tex` (`arXiv:2012.09619`), specifically the infinite Euler
product definition of `Z(G, u)` and Theorem 1 (Hashimoto; Bass):
- `Z(G, u)⁻¹ = ∏_{[C]} (1 - u^{|C|}) = det(I_{2m} - u(B - J₀))`:
  `thm_ihara_euler_product_reciprocal`, `thm_ihara_euler_product`, `thm_ihara_power_series`.
- `det(I_{2m} - u(B - J₀)) = (1 - u²)^{m - n} det(I_n - u A(G) + u² (D_G - I_n))`:
  `thm_ihara_bass_zpow`, `thm_ihara_bass_field`, `thm_ihara_euler_product_bass`.

## Formalization Notes

None.
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2012_09619

/-! ### 1. Hashimoto Edge Matrix Equivalence -/

section EdgeMatrixBridge

variable {V : Type*} (G : SimpleGraph V)

/-- The paper's edge matrix `edgeMatrix G` (`B - J₀`) coincides with the canonical Hashimoto
non-backtracking matrix `G.hashimotoMatrix R` over every ring `R`. -/
theorem edgeMatrix_eq_hashimotoMatrix [DecidableEq V] (R : Type*) [Ring R] :
    (edgeMatrix G : Matrix G.Dart G.Dart R) = G.hashimotoMatrix R := by
  ext e f
  simp only [edgeMatrix_apply, SimpleGraph.hashimotoMatrix_apply]
  by_cases hfe : f = e.symm
  · subst hfe; simp
  · simp [hfe]

end EdgeMatrixBridge

/-! ### 2. Cycle Equivalence Bridge (`DartWalk` vs `SimpleGraph.PrimeReducedCycleClass`) -/

section CycleBridge

variable {V : Type*} {G : SimpleGraph V}

local instance instNeZeroDartWalkArcs (C : DartWalk G) : NeZero C.arcs.length :=
  ⟨Nat.ne_of_gt (List.length_pos_iff_ne_nil.mpr C.nonempty)⟩

private lemma fin_add_one_val_lt {n : ℕ} [NeZero n] (i : Fin n) (hi : i.val + 1 < n) :
    (i + 1 : Fin n).val = i.val + 1 := by
  simp only [Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]

private lemma fin_add_one_val_last {n : ℕ} [NeZero n] (i : Fin n) (hi : i.val + 1 = n) :
    (i + 1 : Fin n).val = 0 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))) with h1 | h1
  · have hn1 : n = 1 := h1.symm; subst hn1
    exact congrArg Fin.val (Subsingleton.elim (i + 1) 0)
  · simp only [Fin.val_add, Fin.val_one']; rw [Nat.mod_eq_of_lt h1, hi, Nat.mod_self]

private lemma getElem_flatten_replicate {α : Type*} (L : List α) (hL : L ≠ []) :
    ∀ (r j : ℕ) (hj : j < (List.replicate r L).flatten.length),
      (List.replicate r L).flatten[j] =
        L[j % L.length]'(Nat.mod_lt j (List.length_pos_iff_ne_nil.mpr hL))
  | 0, _, hj => by simp at hj
  | r + 1, j, hj => by
    simp only [List.replicate_succ, List.flatten_cons] at hj ⊢
    by_cases hlt : j < L.length
    · rw [List.getElem_append_left hlt]; congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · have hle : L.length ≤ j := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hle,
        getElem_flatten_replicate L hL r (j - L.length) (by rw [List.length_append] at hj; omega)]
      congr 1; exact (Nat.mod_eq_sub_mod hle).symm

private def dartWalkToClosed (C : DartWalk G) (hred : IsReducedCycle C) :
    G.ClosedReducedDartWalk C.arcs.length where
  dart i := C.arcs[i.val]
  adj i := by
    obtain ⟨hclosed, _, _⟩ := (isReducedCycle_iff C).mp hred
    by_cases hi : i.val + 1 < C.arcs.length
    · simpa [fin_add_one_val_lt i hi] using C.coherent i.val hi
    · have hcl : (C.arcs.head C.nonempty).fst = (C.arcs.getLast C.nonempty).snd := by
        simpa [DartWalk.isClosed_def, DartWalk.origin_def, DartWalk.terminus_def] using hclosed
      rw [List.head_eq_getElem C.nonempty, List.getLast_eq_getElem C.nonempty] at hcl
      simpa [fin_add_one_val_last i (by omega), show i.val = C.arcs.length - 1 by omega]
        using hcl.symm
  nonbacktracking i := by
    obtain ⟨_, hbf, hwrap⟩ := (isReducedCycle_iff C).mp hred
    by_cases hi : i.val + 1 < C.arcs.length
    · simpa [fin_add_one_val_lt i hi] using (isBacktrackFree_def C).mp hbf i.val hi
    · rw [List.head_eq_getElem C.nonempty, List.getLast_eq_getElem C.nonempty] at hwrap
      simpa [fin_add_one_val_last i (by omega), show i.val = C.arcs.length - 1 by omega]
        using hwrap

/-- Every reduced cycle in a simple graph has length at least `3`. -/
theorem three_le_length_of_isReducedCycle {C : DartWalk G} (hred : IsReducedCycle C) :
    3 ≤ C.length := by
  rw [DartWalk.length_def]
  exact (dartWalkToClosed C hred).three_le_length

private def closedToDartWalk {n : ℕ} [NeZero n] (w : G.ClosedReducedDartWalk n) : DartWalk G where
  arcs := List.ofFn w.dart
  nonempty := fun hnil ↦ NeZero.ne n (by rw [← List.length_ofFn (f := w.dart)]; simp [hnil])
  coherent i hi := by
    rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
    have hidx : (⟨i, by omega⟩ + 1 : Fin n) = ⟨i + 1, hi⟩ :=
      Fin.ext (fin_add_one_val_lt ⟨i, by omega⟩ hi)
    simpa [hidx] using w.adj ⟨i, by omega⟩

private lemma isReducedCycle_closedToDartWalk {n : ℕ} [NeZero n] (w : G.ClosedReducedDartWalk n) :
    IsReducedCycle (closedToDartWalk w) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlast : (⟨n - 1, by omega⟩ + 1 : Fin n) = ⟨0, hn⟩ :=
    Fin.ext (fin_add_one_val_last ⟨n - 1, by omega⟩ (by dsimp; omega))
  rw [isReducedCycle_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [DartWalk.isClosed_def, DartWalk.origin_def, DartWalk.terminus_def,
      List.head_eq_getElem, List.getLast_eq_getElem]
    have hadj := w.adj ⟨n - 1, by omega⟩; rw [hlast] at hadj
    simpa [closedToDartWalk] using hadj.symm
  · rw [isBacktrackFree_def]; intro i hi
    have hi' : i + 1 < n := by simpa [closedToDartWalk] using hi
    have hnb := w.nonbacktracking ⟨i, by omega⟩
    rw [show (⟨i, by omega⟩ + 1 : Fin n) = ⟨i + 1, hi'⟩ from
      Fin.ext (fin_add_one_val_lt ⟨i, by omega⟩ hi')] at hnb
    simpa [closedToDartWalk] using hnb
  · rw [List.head_eq_getElem, List.getLast_eq_getElem]
    have hnb := w.nonbacktracking ⟨n - 1, by omega⟩; rw [hlast] at hnb
    simpa [closedToDartWalk] using hnb

private lemma closedToDartWalk_dartWalkToClosed (C : DartWalk G) (hred : IsReducedCycle C) :
    closedToDartWalk (dartWalkToClosed C hred) = C := by
  apply DartWalk.ext
  apply List.ext_getElem (by simp [closedToDartWalk])
  intro i _ _; simp [closedToDartWalk, dartWalkToClosed]

private lemma period_gcd {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
    let Per (m : ℕ) : Prop := ∀ i : Fin n, f ⟨(i.val + m) % n, Nat.mod_lt _ hn⟩ = f i
    ∀ a b : ℕ, Per a → Per b → Per (Nat.gcd a b) := by
  intro Per a b
  have hsub : ∀ {x y : ℕ}, y ≤ x → Per x → Per y → Per (x - y) := fun {x y} hle hx hy i ↦ by
    let j : Fin n := ⟨(i.val + (x - y)) % n, Nat.mod_lt _ hn⟩
    have hmod : (j.val + y) % n = (i.val + x) % n := by
      dsimp only [j]; rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hle]
    exact (hy j).symm.trans (by simpa [hmod] using hx i)
  suffices h : ∀ s a b : ℕ, a + b = s → Per a → Per b → Per (Nat.gcd a b) from h (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simpa using hb
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simpa using ha
      · by_cases hab : a ≤ b
        · rw [Nat.gcd_comm a b, ← Nat.gcd_sub_self_left hab, Nat.gcd_comm]
          exact ih (a + (b - a)) (by omega) a (b - a) rfl ha (hsub hab hb ha)
        · have hba : b ≤ a := Nat.le_of_not_ge hab
          rw [(Nat.gcd_sub_self_left hba).symm]
          exact ih ((a - b) + b) (by omega) (a - b) b rfl (hsub hba ha hb) hb

private lemma period_mul {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) (d : ℕ)
    (hd : ∀ i : Fin n, f ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ = f i) :
    ∀ (q : ℕ) (i : Fin n), f ⟨(i.val + d * q) % n, Nat.mod_lt _ hn⟩ = f i
  | 0, i => by simp [Nat.mod_eq_of_lt i.isLt]
  | q + 1, i => by
    have hmod : (i.val + d * (q + 1)) % n = ((i.val + d * q) % n + d) % n := by
      rw [Nat.mod_add_mod, mul_add, mul_one, add_assoc]
    simpa [hmod] using (hd ⟨(i.val + d * q) % n, Nat.mod_lt _ hn⟩).trans
      (period_mul hn f d hd q i)

private lemma isPrimitive_of_isPrimeCycle (C : DartWalk G) (hred : IsReducedCycle C)
    (hprime : IsPrimeCycle C) : (dartWalkToClosed C hred).IsPrimitive := by
  let n := C.arcs.length
  have hn : 0 < n := List.length_pos_iff_ne_nil.mpr C.nonempty
  set w := dartWalkToClosed C hred
  intro k hk
  by_contra hk0
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
  let d := Nat.gcd k.val n
  have hd_per : ∀ i : Fin n, w.dart ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ = w.dart i :=
    period_gcd hn w.dart k.val n
      (fun i ↦ by rw [show (⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = i + k from
        Fin.ext (Fin.val_add i k).symm]; exact hk i)
      (fun i ↦ by simp [Nat.mod_eq_of_lt i.isLt])
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hk_pos
  have hd_lt : d < n := lt_of_le_of_lt (Nat.le_of_dvd hk_pos (Nat.gcd_dvd_left k.val n)) k.isLt
  let r := n / d
  have hdr : d * r = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right k.val n)
  have hr2 : 2 ≤ r := by
    by_contra hrlt
    have hle : n ≤ d := hdr ▸ (Nat.mul_le_mul_left d (by omega : r ≤ 1)).trans_eq (mul_one d)
    omega
  let B : DartWalk G :=
    { arcs := List.ofFn fun i : Fin d ↦ w.dart ⟨i.val, lt_trans i.isLt hd_lt⟩
      nonempty := fun hnil ↦ by
        have hlen := congrArg List.length hnil
        rw [List.length_ofFn, List.length_nil] at hlen; omega
      coherent := fun i hi ↦ by
        rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
        have hidx : (⟨i, by omega⟩ + 1 : Fin n) = ⟨i + 1, lt_trans hi hd_lt⟩ :=
          Fin.ext (fin_add_one_val_lt ⟨i, by omega⟩ (lt_trans hi hd_lt))
        simpa [hidx] using w.adj ⟨i, by omega⟩ }
  have hB_closed : B.IsClosed := by
    rw [DartWalk.isClosed_def, DartWalk.origin_def, DartWalk.terminus_def,
      List.head_eq_getElem, List.getLast_eq_getElem]
    have hstep := w.adj ⟨d - 1, by omega⟩
    rw [show (⟨d - 1, by omega⟩ + 1 : Fin n) = ⟨d, hd_lt⟩ from
      Fin.ext ((fin_add_one_val_lt ⟨d - 1, by omega⟩ (by dsimp; omega)).trans
        (Nat.sub_add_cancel hd_pos))] at hstep
    have hd0 := hd_per ⟨0, hn⟩
    simp only [zero_add, Nat.mod_eq_of_lt hd_lt] at hd0
    rw [hd0] at hstep; simpa [B] using hstep.symm
  have hC_eq : C = B.pow hB_closed r (by omega) := by
    apply DartWalk.ext; rw [DartWalk.arcs_pow]
    have hB_len : B.arcs.length = d := by simp [B]
    have hlen : C.arcs.length = (List.replicate r B.arcs).flatten.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate, hB_len, n, mul_comm, hdr]
    apply List.ext_getElem hlen; intro j hj _
    rw [getElem_flatten_replicate B.arcs B.nonempty r j (hlen ▸ hj)]
    have hB_get :
        B.arcs[j % B.arcs.length]'(Nat.mod_lt j (List.length_pos_iff_ne_nil.mpr B.nonempty)) =
          w.dart ⟨j % d, lt_trans (Nat.mod_lt j hd_pos) hd_lt⟩ := by simp [B, hB_len]
    rw [hB_get]
    have hmul := period_mul hn w.dart d hd_per (j / d)
      ⟨j % d, lt_trans (Nat.mod_lt j hd_pos) hd_lt⟩
    have hj_decomp : (j % d + d * (j / d)) % n = j := by
      rw [add_comm, Nat.div_add_mod j d, Nat.mod_eq_of_lt hj]
    have hw_eq : w.dart ⟨j, hj⟩ = w.dart ⟨j % d, lt_trans (Nat.mod_lt j hd_pos) hd_lt⟩ := by
      simpa [hj_decomp] using hmul
    exact hw_eq
  exact (isPrimeCycle_iff C).mp hprime |>.2 B hB_closed r hr2 hC_eq

private lemma isPrimeCycle_of_isPrimitive (C : DartWalk G) (hred : IsReducedCycle C)
    (hprim : (dartWalkToClosed C hred).IsPrimitive) : IsPrimeCycle C := by
  let n := C.arcs.length
  rw [isPrimeCycle_iff]
  refine ⟨((isReducedCycle_iff C).mp hred).1, fun B hB r hr hC_eq ↦ ?_⟩
  let d := B.arcs.length
  have hd_pos : 0 < d := List.length_pos_iff_ne_nil.mpr B.nonempty
  have hC_arcs : C.arcs = (List.replicate r B.arcs).flatten := by rw [hC_eq, DartWalk.arcs_pow]
  have hn_eq : n = r * d := by
    have := congrArg List.length hC_arcs
    simpa [n, d, List.length_flatten, List.map_replicate, List.sum_replicate] using this
  let k : Fin n := ⟨d, by nlinarith⟩
  have hk_eq0 : k = 0 := hprim k fun i ↦ by
    change C.arcs[(i + k).val] = C.arcs[i.val]
    have hC1 : C.arcs[(i + k).val] =
        (List.replicate r B.arcs).flatten[(i + k).val]'(hC_arcs ▸ (i + k).isLt) := by
      simp only [hC_arcs]
    have hC2 : C.arcs[i.val] =
        (List.replicate r B.arcs).flatten[i.val]'(hC_arcs ▸ i.isLt) := by
      simp only [hC_arcs]
    rw [hC1, hC2, getElem_flatten_replicate B.arcs B.nonempty r (i + k).val (hC_arcs ▸ (i +
      k).isLt),
      getElem_flatten_replicate B.arcs B.nonempty r i.val (hC_arcs ▸ i.isLt)]
    congr 1; change (i.val + d) % n % d = i.val % d
    rw [Nat.mod_mod_of_dvd (i.val + d) ⟨r, by linarith⟩, Nat.add_mod_right]
  have : d = 0 := congrArg Fin.val hk_eq0
  omega

private lemma isPrimeCycle_closedToDartWalk {n : ℕ} [NeZero n] (w : G.ClosedReducedDartWalk n)
    (hw : w.IsPrimitive) : IsPrimeCycle (closedToDartWalk w) := by
  refine isPrimeCycle_of_isPrimitive (closedToDartWalk w) (isReducedCycle_closedToDartWalk w) ?_
  have hlen : (closedToDartWalk w).arcs.length = n := List.length_ofFn
  intro k hk
  let k' : Fin n := Fin.cast hlen k
  have hk0 : k' = 0 := hw k' fun i ↦ by
    have h := hk (Fin.cast hlen.symm i)
    simp only [dartWalkToClosed, closedToDartWalk, List.getElem_ofFn] at h
    have h1 : i + k' = ⟨(Fin.cast hlen.symm i + k).val,
        Nat.lt_of_lt_of_eq (Fin.cast hlen.symm i + k).isLt hlen⟩ := by
      ext; simp only [Fin.val_add, Fin.val_cast, k', hlen]
    have h2 : (⟨(Fin.cast hlen.symm i).val,
        Nat.lt_of_lt_of_eq (Fin.cast hlen.symm i).isLt hlen⟩ : Fin n) = i := by
      ext; simp only [Fin.val_cast]
    exact (congrArg w.dart h1).trans (h.trans (congrArg w.dart h2))
  exact Fin.ext (by simpa [k'] using congrArg Fin.val hk0)

private lemma primeReducedCycleSetoid_of_isRotated {C₁ C₂ : DartWalk G}
    (hred₁ : IsReducedCycle C₁) (hprime₁ : IsPrimeCycle C₁)
    (hred₂ : IsReducedCycle C₂) (hprime₂ : IsPrimeCycle C₂)
    (hrot : List.IsRotated C₁.arcs C₂.arcs) :
    (SimpleGraph.primeReducedCycleSetoid G).r
      ⟨⟨C₁.arcs.length, List.length_pos_iff_ne_nil.mpr C₁.nonempty⟩,
        ⟨dartWalkToClosed C₁ hred₁, isPrimitive_of_isPrimeCycle C₁ hred₁ hprime₁⟩⟩
      ⟨⟨C₂.arcs.length, List.length_pos_iff_ne_nil.mpr C₂.nonempty⟩,
        ⟨dartWalkToClosed C₂ hred₂, isPrimitive_of_isPrimeCycle C₂ hred₂ hprime₂⟩⟩ := by
  obtain ⟨m, hm⟩ := hrot
  have hlen : C₁.arcs.length = C₂.arcs.length := by rw [← hm, List.length_rotate]
  have hn₁ : 0 < C₁.arcs.length := List.length_pos_iff_ne_nil.mpr C₁.nonempty
  refine ⟨Subtype.ext hlen, ⟨m % C₁.arcs.length, Nat.mod_lt m hn₁⟩, fun i ↦ ?_⟩
  change C₁.arcs[(i.val + m % C₁.arcs.length) % C₁.arcs.length]'(Nat.mod_lt _ hn₁) =
    C₂.arcs[i.val]'(hlen ▸ i.isLt)
  have hC₂ : C₂.arcs[i.val]'(hlen ▸ i.isLt) =
      (C₁.arcs.rotate m)[i.val]'(by rw [List.length_rotate]; exact i.isLt) := by simp only [hm]
  rw [hC₂, List.getElem_rotate]
  congr 1; exact Nat.add_mod_mod i.val m C₁.arcs.length

private lemma isRotated_of_primeReducedCycleSetoid {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (w₁ : G.PrimitiveReducedDartWalk n₁) (w₂ : G.PrimitiveReducedDartWalk n₂)
    (hrel : (SimpleGraph.primeReducedCycleSetoid G).r
      ⟨⟨n₁, Nat.pos_of_ne_zero (NeZero.ne n₁)⟩, w₁⟩
      ⟨⟨n₂, Nat.pos_of_ne_zero (NeZero.ne n₂)⟩, w₂⟩) :
    List.IsRotated (closedToDartWalk w₁.1).arcs (closedToDartWalk w₂.1).arcs := by
  obtain ⟨h, k, hk⟩ := hrel
  have hlen : n₁ = n₂ := congrArg Subtype.val h; subst hlen
  refine ⟨k.val, List.ext_getElem (by simp [closedToDartWalk]) fun i hi _ ↦ ?_⟩
  have hi' : i < n₁ := by simpa [closedToDartWalk] using hi
  rw [List.getElem_rotate]
  simp only [closedToDartWalk, List.length_ofFn, List.getElem_ofFn]
  rw [← show (⟨i, hi'⟩ + k : Fin n₁) =
    ⟨(i + k.val) % n₁, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n₁))⟩ from
    Fin.ext (Fin.val_add _ _)]
  exact hk ⟨i, hi'⟩

/-- Explicit bijection between the paper's `PrimeReducedCycleClass G` (quotient of `DartWalk`) and
the canonical `G.PrimeReducedCycleClass` (quotient of `ClosedReducedDartWalk`). -/
noncomputable def primeReducedCycleClassEquiv (G : SimpleGraph V) :
    PrimeReducedCycleClass G ≃ G.PrimeReducedCycleClass where
  toFun c :=
    let C := c.2.choose; let hspec := c.2.choose_spec
    SimpleGraph.PrimeReducedCycleClass.mk
      ⟨dartWalkToClosed C hspec.2.1, isPrimitive_of_isPrimeCycle C hspec.2.1 hspec.2.2⟩
  invFun x :=
    Quotient.liftOn x
      (fun p ↦
        let : NeZero p.1.1 := ⟨Nat.ne_of_gt p.1.2⟩
        let C := closedToDartWalk p.2.1
        ⟨Quotient.mk (cycleSetoid G) C,
          ⟨C, rfl, isReducedCycle_closedToDartWalk p.2.1,
            isPrimeCycle_closedToDartWalk p.2.1 p.2.2⟩⟩)
      (fun p₁ p₂ hrel ↦ by
        apply Subtype.ext; apply Quotient.sound
        let : NeZero p₁.1.1 := ⟨Nat.ne_of_gt p₁.1.2⟩
        let : NeZero p₂.1.1 := ⟨Nat.ne_of_gt p₂.1.2⟩
        exact (cycleSetoid_r _ _).mpr (isRotated_of_primeReducedCycleSetoid p₁.2 p₂.2 hrel))
  left_inv c := by
    apply Subtype.ext; dsimp only
    let C := c.2.choose; let hspec := c.2.choose_spec
    change Quotient.mk (cycleSetoid G) (closedToDartWalk (dartWalkToClosed C hspec.2.1)) = c.1
    rw [closedToDartWalk_dartWalkToClosed C hspec.2.1]; exact hspec.1
  right_inv x := by
    induction x using Quotient.ind with
    | _ p =>
      rcases p with ⟨⟨n, hn⟩, w⟩
      let : NeZero n := ⟨Nat.ne_of_gt hn⟩
      dsimp only
      let C₀ := closedToDartWalk w.1
      let hex : ∃ C : DartWalk G, Quotient.mk (cycleSetoid G) C = Quotient.mk (cycleSetoid G) C₀ ∧
          IsReducedCycle C ∧ IsPrimeCycle C :=
        ⟨C₀, rfl, isReducedCycle_closedToDartWalk w.1, isPrimeCycle_closedToDartWalk w.1 w.2⟩
      let C := hex.choose; let hspec := hex.choose_spec
      apply Quotient.sound
      have hrel := primeReducedCycleSetoid_of_isRotated hspec.2.1 hspec.2.2
        (isReducedCycle_closedToDartWalk w.1) (isPrimeCycle_closedToDartWalk w.1 w.2)
        ((cycleSetoid_r C C₀).mp (Quotient.exact hspec.1))
      have hC₀_rel :
          (SimpleGraph.primeReducedCycleSetoid G).r
            ⟨⟨C₀.arcs.length, List.length_pos_iff_ne_nil.mpr C₀.nonempty⟩,
              ⟨dartWalkToClosed C₀ (isReducedCycle_closedToDartWalk w.1),
                isPrimitive_of_isPrimeCycle C₀ (isReducedCycle_closedToDartWalk w.1)
                  (isPrimeCycle_closedToDartWalk w.1 w.2)⟩⟩
            ⟨⟨n, hn⟩, w⟩ := by
        refine ⟨Subtype.ext (List.length_ofFn (f := w.1.dart)),
          ⟨0, List.length_pos_iff_ne_nil.mpr C₀.nonempty⟩, fun i ↦ ?_⟩
        simp only [dartWalkToClosed, C₀, closedToDartWalk, List.getElem_ofFn]
        congr 1; ext
        exact (Fin.val_add i ⟨0, List.length_pos_iff_ne_nil.mpr C₀.nonempty⟩).trans
          (by simp [Nat.mod_eq_of_lt i.isLt]; rfl)
      exact (SimpleGraph.primeReducedCycleSetoid G).iseqv.trans hrel hC₀_rel

/-- The cycle bijection `primeReducedCycleClassEquiv` preserves cycle length. -/
@[simp]
theorem length_primeReducedCycleClassEquiv (c : PrimeReducedCycleClass G) :
    (primeReducedCycleClassEquiv G c).length = c.1.length := by
  let C := c.2.choose; let hspec := c.2.choose_spec
  change (SimpleGraph.PrimeReducedCycleClass.mk
    ⟨dartWalkToClosed C hspec.2.1, isPrimitive_of_isPrimeCycle C hspec.2.1 hspec.2.2⟩).length =
    c.1.length
  rw [SimpleGraph.PrimeReducedCycleClass.length_mk, ← hspec.1, CycleClass.length_mk,
    DartWalk.length_def]

end CycleBridge

/-! ### 3. Theorem 1 (Hashimoto–Bass): Full Infinite Euler Product and Unrestricted `zpow` Form -/

section TheoremOne

variable {V : Type*} (G : SimpleGraph V)

/-- **Hashimoto's Euler product (canonical cycle indexing)**: for `‖u‖ * |D(G)| < 1`,
`∏_{[C]} (1 - u^{|C|}) = det(I - u (B - J₀))` unconditionally over `G.PrimeReducedCycleClass`. -/
theorem thm_ihara_euler_product_reciprocal_canonical [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u : ℂ} (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    HasProd (fun c : G.PrimeReducedCycleClass ↦ 1 - u ^ c.length)
      ((1 : Matrix G.Dart G.Dart ℂ) - u • edgeMatrix G).det := by
  rw [edgeMatrix_eq_hashimotoMatrix G ℂ]
  exact G.hasProd_one_sub_primeReducedCycleClass hu

/-- **Hashimoto's reciprocal Euler product**: for `‖u‖ * |D(G)| < 1`,
`∏_{[C]} (1 - u^{|C|}) = det(I - u (B - J₀))` unconditionally over `PrimeReducedCycleClass G`. -/
theorem thm_ihara_euler_product_reciprocal [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u : ℂ} (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    HasProd (fun c : PrimeReducedCycleClass G ↦ 1 - u ^ c.1.length)
      ((1 : Matrix G.Dart G.Dart ℂ) - u • edgeMatrix G).det :=
  ((primeReducedCycleClassEquiv G).hasProd_iff.mpr
    (thm_ihara_euler_product_reciprocal_canonical G hu)).congr_fun fun c ↦ by
      simp [Function.comp_apply, length_primeReducedCycleClassEquiv]

/-- **Hashimoto's Ihara zeta Euler product**: for `‖u‖ * |D(G)| < 1`,
`Z(G, u) = ∏_{[C]} (1 - u^{|C|})⁻¹ = det(I - u (B - J₀))⁻¹` unconditionally over
`PrimeReducedCycleClass G`. -/
theorem thm_ihara_euler_product [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u : ℂ} (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) :
    HasProd (fun c : PrimeReducedCycleClass G ↦ (1 - u ^ c.1.length)⁻¹)
      ((1 : Matrix G.Dart G.Dart ℂ) - u • edgeMatrix G).det⁻¹ := by
  have hcanon : HasProd (fun c : G.PrimeReducedCycleClass ↦ (1 - u ^ c.length)⁻¹)
      ((1 : Matrix G.Dart G.Dart ℂ) - u • edgeMatrix G).det⁻¹ := by
    rw [edgeMatrix_eq_hashimotoMatrix G ℂ]
    exact G.hasProd_inv_one_sub_primeReducedCycleClass hu
  exact ((primeReducedCycleClassEquiv G).hasProd_iff.mpr hcanon).congr_fun fun c ↦ by
    simp [Function.comp_apply, length_primeReducedCycleClassEquiv]

/-- **Bass's determinant formula (unrestricted `zpow` form over commutative rings)**: for any finite
simple graph `G` (including trees and forests with `|E| < |V|`) and any `u : R` with
`hu : IsUnit (1 - u ^ 2)`,
`det(I - u (B - J₀)) = (1 - u²)^{|E| - |V|} det(I - u A(G) + u² (D_G - I))`. -/
theorem thm_ihara_bass_zpow [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {R : Type*} [CommRing R] {u : R} (hu : IsUnit (1 - u ^ 2)) :
    ((1 : Matrix G.Dart G.Dart R) - u • edgeMatrix G).det =
      ((hu.unit ^ ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) : Rˣ) : R) *
        ((1 : Matrix V V R) - u • G.adjMatrix R + u ^ 2 • (degMatrix G R - 1)).det := by
  rw [edgeMatrix_eq_hashimotoMatrix G R, degMatrix_def]
  exact G.bass_det_identity_of_isUnit hu

/-- **Bass's determinant formula (unrestricted field form)**: over any field `K` and any `u : K`
with `u ^ 2 ≠ 1` (covering trees, forests, and arbitrary finite simple graphs),
`det(I - u (B - J₀)) = (1 - u²)^{|E| - |V|} det(I - u A(G) + u² (D_G - I))`. -/
theorem thm_ihara_bass_field [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {K : Type*} [Field K] {u : K} (hu : u ^ 2 ≠ 1) :
    ((1 : Matrix G.Dart G.Dart K) - u • edgeMatrix G).det =
      (1 - u ^ 2) ^ ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) *
        ((1 : Matrix V V K) - u • G.adjMatrix K + u ^ 2 • (degMatrix G K - 1)).det := by
  have his : IsUnit (1 - u ^ 2) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu.symm)
  have h := thm_ihara_bass_zpow G his
  rwa [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec] at h

/-- **Hashimoto–Bass combined Euler product and Bass determinant chain**: for `‖u‖ * |D(G)| < 1`
and `u ^ 2 ≠ 1`,
`∏_{[C]} (1 - u^{|C|}) = (1 - u²)^{|E| - |V|} det(I - u A(G) + u² (D_G - I))`. -/
theorem thm_ihara_euler_product_bass [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u : ℂ} (hu : ‖u‖ * (Fintype.card G.Dart : ℝ) < 1) (hu2 : u ^ 2 ≠ 1) :
    HasProd (fun c : PrimeReducedCycleClass G ↦ 1 - u ^ c.1.length)
      ((1 - u ^ 2) ^ ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) *
        ((1 : Matrix V V ℂ) - u • G.adjMatrix ℂ + u ^ 2 • (degMatrix G ℂ - 1)).det) := by
  rw [← thm_ihara_bass_field G hu2]
  exact thm_ihara_euler_product_reciprocal G hu

/-- **Ihara–Selberg formal power series identity**: over any commutative ring `R`,
`ζ_G(X) * det(I - X (B - J₀)) = 1` in `R⟦X⟧`. -/
theorem thm_ihara_power_series [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (R : Type*) [CommRing R] :
    G.iharaZetaSeries R *
        ((1 : Matrix G.Dart G.Dart (PowerSeries R)) -
          (PowerSeries.X : PowerSeries R) • (edgeMatrix G).map PowerSeries.C).det =
      1 := by
  rw [edgeMatrix_eq_hashimotoMatrix G R]
  exact G.iharaZetaSeries_mul_det_one_sub_X_smul R

/-- Concrete tree witness (`K₂` on `Fin 2`, where `|E| = 1 < 2 = |V|` so `|E| - |V| = -1`):
`thm_ihara_bass_field` holds with negative exponent `(1 - u²)⁻¹` over any field `K`. -/
theorem ihara_bass_field_completeGraph_fin_two {K : Type*} [Field K] {u : K} (hu : u ^ 2 ≠ 1) :
    ((1 : Matrix (⊤ : SimpleGraph (Fin 2)).Dart (⊤ : SimpleGraph (Fin 2)).Dart K) -
        u • edgeMatrix (⊤ : SimpleGraph (Fin 2))).det =
      (1 - u ^ 2)⁻¹ *
        ((1 : Matrix (Fin 2) (Fin 2) K) - u • (⊤ : SimpleGraph (Fin 2)).adjMatrix K +
          u ^ 2 • (degMatrix (⊤ : SimpleGraph (Fin 2)) K - 1)).det := by
  have h := thm_ihara_bass_field (⊤ : SimpleGraph (Fin 2)) hu
  have hexp : (((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℤ) -
      (Fintype.card (Fin 2) : ℤ)) = -1 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  rwa [hexp, _root_.zpow_neg_one] at h

end TheoremOne

end Papers.arxiv_2012_09619
