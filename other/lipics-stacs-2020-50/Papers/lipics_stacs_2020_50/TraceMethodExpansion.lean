module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodLinkages

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selective Trace Operator, Claim 69, Lemma 68, and Linkage Expansion (Equations (12)–(14))

Section F.1–F.2 selective trace operator and linkage expansion from Sidhanth Mohanty, Ryan
O'Donnell, and Pedro Paredes, *The SDP Value for Random Two-Eigenvalue CSPs* (LIPIcs STACS 2020,
50:1–50:17, DOI: `10.4230/LIPIcs.STACS.2020.50`):

## Main definitions

- `InstanceDart.rev`: reversal of an instance dart when the atoms `A j` are symmetric.
- `IsExternallyTFNomadicWalk`: predicate that a length-`ℓ` dart walk is nomadic and every touched
  vertex is `ℓ`-tangle-free in `H.bipartiteGraph`.
- `tangleFreeNomadic` (`B_n^{(ℓ)}`) and `selectiveTrace` (`S = tr((B_n^{(ℓ)} (B_n^{(ℓ)})ᵀ)^k)`).

## Main results

- `selectiveTrace_nonneg` (**Claim 69**): `0 ≤ S`.
- `selectiveTrace_eq_trace_of_isTangleFree` (**Lemma 68**): `S = tr((B_n^ℓ (B_n^ℓ)ᵀ)^k)` whenever
  `H.bipartiteGraph` is `ℓ`-tangle-free.
- `selectiveTrace_eq_sum_linkages` (**Equations (12)–(14)**): exact expansion of `S` as the
  signed sum over externally `ℓ`-tangle-free `(2k × 2ℓ)`-nonbacktracking `A`-linkages in `H`.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix
open Matrix SimpleGraph

/-- Reversal of a dart `(j, b, i → i')` to `(j, b, i' → i)` when every atom `A j` is symmetric. -/
def InstanceDart.rev {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (d : InstanceDart (n := n) A) : InstanceDart (n := n) A where
  grp := d.grp
  copy := d.copy
  src := d.tgt
  tgt := d.src
  nonzero := by
    have hsym : A d.grp d.tgt d.src = A d.grp d.src d.tgt := by
      have := congr_fun (congr_fun (hA d.grp) d.src) d.tgt
      simpa [Matrix.transpose_apply] using this
    rw [hsym]
    exact d.nonzero

theorem InstanceDart.rev_rev {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (d : InstanceDart (n := n) A) :
    (d.rev hA).rev hA = d := by
  cases d; rfl

theorem InstanceDart.rev_srcVertex {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (d : InstanceDart (n := n) A) (H : ConstraintLift r c n) :
    (d.rev hA).srcVertex H = d.tgtVertex H := by
  rw [InstanceDart.srcVertex_eq, InstanceDart.tgtVertex_eq]; rfl

theorem InstanceDart.rev_tgtVertex {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (d : InstanceDart (n := n) A) (H : ConstraintLift r c n) :
    (d.rev hA).tgtVertex H = d.srcVertex H := by
  rw [InstanceDart.srcVertex_eq, InstanceDart.tgtVertex_eq]; rfl

theorem InstanceDart.rev_weight {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (d : InstanceDart (n := n) A) (ξ : SignAssignment r c n) :
    (d.rev hA).weight ξ = d.weight ξ := by
  rw [InstanceDart.weight_eq, InstanceDart.weight_eq, signedAtomWeight_eq, signedAtomWeight_eq]
  have hsym : A d.grp d.tgt d.src = A d.grp d.src d.tgt := by
    have := congr_fun (congr_fun (hA d.grp) d.src) d.tgt
    simpa [Matrix.transpose_apply] using this
  dsimp [InstanceDart.rev]
  rw [hsym]; ring

/-- Predicate that a length-`ℓ` dart sequence `w : Fin (ℓ + 1) → InstanceDart A` is a nomadic
walk in `H` whose every touched variable and constraint vertex is `ℓ`-tangle-free in
`H.bipartiteGraph`. -/
def IsExternallyTFNomadicWalk {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (H : ConstraintLift r c n) (ℓ : ℕ) (w : Fin (ℓ + 1) → InstanceDart (n := n) A) : Prop :=
  (∀ t : Fin ℓ, (w t.castSucc).tgtVertex H = (w t.succ).srcVertex H ∧
    (w t.castSucc).grp ≠ (w t.succ).grp) ∧
  (∀ t : Fin (ℓ + 1),
    IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inl ((w t).srcVertex H)) ∧
    IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inr ((w t).grp, (w t).copy)) ∧
    IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inl ((w t).tgtVertex H)))

/-- **Selective trace operator `B_n^{(ℓ)}` (Claim 69)**: restricts `B_n^ℓ` to nomadic walks whose
every touched vertex is `ℓ`-tangle-free in `H.bipartiteGraph`. -/
noncomputable def tangleFreeNomadic {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (ℓ : ℕ) :
    Matrix (InstanceDart (n := n) A) (InstanceDart (n := n) A) ℝ := by
  classical
  exact Matrix.of fun d₀ dℓ ↦
    ∑ w : Fin (ℓ + 1) → InstanceDart (n := n) A,
      if w 0 = d₀ ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = dℓ ∧ IsExternallyTFNomadicWalk H ℓ w
      then ∏ t : Fin ℓ, (w t.succ).weight ξ
      else 0

/-- **Selective trace `S` (Lemma 68 / Claim 69)**: `S := tr((B_n^{(ℓ)} (B_n^{(ℓ)})ᵀ)^k)`. -/
noncomputable def selectiveTrace {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (k ℓ : ℕ) : ℝ :=
  Matrix.trace ((tangleFreeNomadic A H ξ ℓ * (tangleFreeNomadic A H ξ ℓ)ᵀ) ^ k)

/-- **Claim 69**: `S ≥ 0` unconditionally for every lift `H` and signing `ξ`. -/
theorem selectiveTrace_nonneg {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (k ℓ : ℕ) :
    0 ≤ selectiveTrace A H ξ k ℓ :=
  trace_mul_transpose_pow_nonneg (tangleFreeNomadic A H ξ ℓ) k

/-- Walk expansion of `(nomadicMatrix A H ξ) ^ ℓ`. -/
private theorem nomadicMatrix_pow_apply {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (ℓ : ℕ)
    (d₀ dℓ : InstanceDart (n := n) A) :
    ((nomadicMatrix A H ξ) ^ ℓ) d₀ dℓ =
      ∑ w : Fin (ℓ + 1) → InstanceDart (n := n) A,
        if w 0 = d₀ ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = dℓ ∧
            ∀ t : Fin ℓ, (w t.castSucc).tgtVertex H = (w t.succ).srcVertex H ∧
              (w t.castSucc).grp ≠ (w t.succ).grp
        then ∏ t : Fin ℓ, (w t.succ).weight ξ
        else 0 := by
  classical
  induction ℓ generalizing dℓ with
  | zero =>
      let huniq : (Fin 1 → InstanceDart (n := n) A) ≃ InstanceDart (n := n) A :=
        { toFun := fun w ↦ w 0
          invFun := fun d _ ↦ d
          left_inv := fun w ↦ funext fun i ↦ by fin_cases i; rfl
          right_inv := fun _ ↦ rfl }
      rw [pow_zero, Matrix.one_apply, ← Equiv.sum_comp huniq.symm]
      by_cases heq : d₀ = dℓ
      · subst heq
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single d₀]
        · simp [huniq]
        · intro d _ hne; simp [huniq, hne]
        · intro h; exact absurd (Finset.mem_univ d₀) h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        symm
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        have hnot : ¬ (d = d₀ ∧ d = dℓ) := fun h ↦ heq (h.1.symm.trans h.2)
        simp only [huniq, Equiv.coe_fn_symm_mk]
        refine ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.1, hc.2.1⟩ hnot
  | succ ℓ ih =>
      rw [pow_succ, Matrix.mul_apply]
      let eqv : (Fin (ℓ + 2) → InstanceDart (n := n) A) ≃
          (Fin (ℓ + 1) → InstanceDart (n := n) A) × InstanceDart (n := n) A :=
        { toFun := fun w ↦ (fun i ↦ w i.castSucc, w ⟨ℓ + 1, Nat.lt_succ_self _⟩)
          invFun := fun p i ↦ if h : i.1 < ℓ + 1 then p.1 ⟨i.1, h⟩ else p.2
          left_inv := fun w ↦ funext fun i ↦ by
            by_cases h : i.1 < ℓ + 1
            · simp only [h, ↓reduceDIte]; rfl
            · simp only [h, ↓reduceDIte]
              have hi : i = ⟨ℓ + 1, Nat.lt_succ_self _⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
              rw [hi]
          right_inv := fun p ↦ Prod.ext
            (funext fun i ↦ by simp [i.isLt])
            (by simp) }
      rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      simp_rw [ih, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hrhs_collapse :
          (∑ x : InstanceDart (n := n) A,
            if eqv.symm (w, x) 0 = d₀ ∧ eqv.symm (w, x) ⟨ℓ + 1, Nat.lt_succ_self _⟩ = dℓ ∧
                ∀ t : Fin (ℓ + 1),
                  (eqv.symm (w, x) t.castSucc).tgtVertex H = (eqv.symm (w, x) t.succ).srcVertex H ∧
                  (eqv.symm (w, x) t.castSucc).grp ≠ (eqv.symm (w, x) t.succ).grp
            then ∏ t : Fin (ℓ + 1), (eqv.symm (w, x) t.succ).weight ξ
            else 0) =
          if eqv.symm (w, dℓ) 0 = d₀ ∧ eqv.symm (w, dℓ) ⟨ℓ + 1, Nat.lt_succ_self _⟩ = dℓ ∧
              ∀ t : Fin (ℓ + 1),
                (eqv.symm (w, dℓ) t.castSucc).tgtVertex H = (eqv.symm (w, dℓ) t.succ).srcVertex H ∧
                (eqv.symm (w, dℓ) t.castSucc).grp ≠ (eqv.symm (w, dℓ) t.succ).grp
          then ∏ t : Fin (ℓ + 1), (eqv.symm (w, dℓ) t.succ).weight ξ
          else 0 := by
        rw [Finset.sum_eq_single dℓ]
        · intro x _ hne
          refine ite_eq_right_iff.mpr fun hc ↦ ?_
          have hlast : eqv.symm (w, x) ⟨ℓ + 1, Nat.lt_succ_self _⟩ = x := by simp [eqv]
          exact absurd (hlast.symm.trans hc.2.1) hne
        · intro h; exact absurd (Finset.mem_univ dℓ) h
      rw [hrhs_collapse]
      simp only [eqv, Equiv.coe_fn_symm_mk]
      simp_rw [nomadicMatrix_apply]
      by_cases hcond : (w 0 = d₀ ∧ ∀ t : Fin ℓ,
          (w t.castSucc).tgtVertex H = (w t.succ).srcVertex H ∧
            (w t.castSucc).grp ≠ (w t.succ).grp) ∧
          ((w ⟨ℓ, Nat.lt_succ_self ℓ⟩).tgtVertex H = dℓ.srcVertex H ∧
            (w ⟨ℓ, Nat.lt_succ_self ℓ⟩).grp ≠ dℓ.grp)
      · have hall : ∀ t : Fin (ℓ + 1),
            ((if h : t.castSucc.1 < ℓ + 1 then w ⟨t.castSucc.1, h⟩ else dℓ).tgtVertex H =
              (if h : t.succ.1 < ℓ + 1 then w ⟨t.succ.1, h⟩ else dℓ).srcVertex H ∧
            (if h : t.castSucc.1 < ℓ + 1 then w ⟨t.castSucc.1, h⟩ else dℓ).grp ≠
              (if h : t.succ.1 < ℓ + 1 then w ⟨t.succ.1, h⟩ else dℓ).grp) := by
          intro t
          by_cases ht : t.1 < ℓ
          · have h1 : t.castSucc.1 < ℓ + 1 := by simp; omega
            have h2 : t.succ.1 < ℓ + 1 := by simp; omega
            simp only [h1, h2, ↓reduceDIte]
            exact hcond.1.2 ⟨t.1, ht⟩
          · have hteq : t.1 = ℓ := by omega
            have h1 : t.castSucc.1 < ℓ + 1 := by simp; omega
            have h2 : ¬ t.succ.1 < ℓ + 1 := by simp; omega
            simp only [h1, h2, ↓reduceDIte]
            simpa [hteq] using hcond.2
        have hlhs : (∑ d : InstanceDart (n := n) A,
            (if w 0 = d₀ ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = d ∧
                ∀ t : Fin ℓ, (w t.castSucc).tgtVertex H = (w t.succ).srcVertex H ∧
                  (w t.castSucc).grp ≠ (w t.succ).grp
              then ∏ t : Fin ℓ, (w t.succ).weight ξ else 0) *
            (if d.tgtVertex H = dℓ.srcVertex H ∧ d.grp ≠ dℓ.grp then dℓ.weight ξ else 0)) =
            (∏ t : Fin ℓ, (w t.succ).weight ξ) * dℓ.weight ξ := by
          rw [Finset.sum_eq_single (w ⟨ℓ, Nat.lt_succ_self ℓ⟩)]
          · simp [hcond.1.1, hcond.1.2, hcond.2.1, hcond.2.2]
          · intro d _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hlhs]
        have h0 : (0 : ℕ) < ℓ + 1 := Nat.succ_pos ℓ
        have hℓn : ¬ (ℓ + 1 < ℓ + 1) := lt_irrefl _
        simp only [Fin.val_zero, h0, hℓn, ↓reduceDIte, true_and]
        have hrhs_cond : w ⟨0, h0⟩ = d₀ ∧
            ∀ t : Fin (ℓ + 1),
              ((if h : t.castSucc.1 < ℓ + 1 then w ⟨t.castSucc.1, h⟩ else dℓ).tgtVertex H =
                (if h : t.succ.1 < ℓ + 1 then w ⟨t.succ.1, h⟩ else dℓ).srcVertex H ∧
              (if h : t.castSucc.1 < ℓ + 1 then w ⟨t.castSucc.1, h⟩ else dℓ).grp ≠
                (if h : t.succ.1 < ℓ + 1 then w ⟨t.succ.1, h⟩ else dℓ).grp) :=
          ⟨hcond.1.1, hall⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrhs_cond h, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          have ht : t.castSucc.succ.1 < ℓ + 1 := by simp
          simp only [ht, ↓reduceDIte]; rfl
        · have hlast' : ¬ (Fin.last ℓ).succ.1 < ℓ + 1 := by simp
          simp only [hlast', ↓reduceDIte]
      · have hlhs : (∑ d : InstanceDart (n := n) A,
            (if w 0 = d₀ ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = d ∧
                ∀ t : Fin ℓ, (w t.castSucc).tgtVertex H = (w t.succ).srcVertex H ∧
                  (w t.castSucc).grp ≠ (w t.succ).grp
              then ∏ t : Fin ℓ, (w t.succ).weight ξ else 0) *
            (if d.tgtVertex H = dℓ.srcVertex H ∧ d.grp ≠ dℓ.grp then dℓ.weight ξ else 0)) = 0 := by
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          split_ifs with h1 h2
          · exfalso; apply hcond
            exact ⟨⟨h1.1, h1.2.2⟩, h1.2.1 ▸ h2⟩
          · simp
          · simp
          · simp
        rw [hlhs]
        symm
        refine ite_eq_right_iff.mpr fun hgood ↦ ?_
        exfalso; apply hcond
        refine ⟨⟨by simpa using hgood.1, fun t ↦ ?_⟩, ?_⟩
        · have ht := hgood.2.2 t.castSucc
          have h1 : t.castSucc.castSucc.1 < ℓ + 1 := by simp
          have h2 : t.castSucc.succ.1 < ℓ + 1 := by simp
          simp only [h1, h2, ↓reduceDIte] at ht
          exact ht
        · have ht := hgood.2.2 (Fin.last ℓ)
          have h1 : (Fin.last ℓ).castSucc.1 < ℓ + 1 := by simp
          have h2 : ¬ (Fin.last ℓ).succ.1 < ℓ + 1 := by simp
          simp only [h1, h2, ↓reduceDIte] at ht
          exact ht

/-- **Lemma 68**: If `H.bipartiteGraph` is `ℓ`-tangle-free, then `B_n^{(ℓ)} = B_n^ℓ` and hence
`S = tr((B_n^ℓ (B_n^ℓ)ᵀ)^k)`. -/
theorem selectiveTrace_eq_trace_of_isTangleFree {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) (k ℓ : ℕ) (htf : IsTangleFree H.bipartiteGraph ℓ) :
    selectiveTrace A H ξ k ℓ =
      Matrix.trace (((nomadicMatrix A H ξ) ^ ℓ * ((nomadicMatrix A H ξ) ^ ℓ)ᵀ) ^ k) := by
  have hmat : tangleFreeNomadic A H ξ ℓ = (nomadicMatrix A H ξ) ^ ℓ := by
    ext d₀ dℓ
    rw [nomadicMatrix_pow_apply]
    unfold tangleFreeNomadic
    simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hiff : (w 0 = d₀ ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = dℓ ∧ IsExternallyTFNomadicWalk H ℓ w) ↔
        (w 0 = d₀ ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = dℓ ∧
          ∀ t : Fin ℓ, (w t.castSucc).tgtVertex H = (w t.succ).srcVertex H ∧
            (w t.castSucc).grp ≠ (w t.succ).grp) := by
      unfold IsExternallyTFNomadicWalk
      have htf' := (isTangleFree_iff H.bipartiteGraph ℓ).mp htf
      constructor
      · rintro ⟨h0, h1, h2, _⟩; exact ⟨h0, h1, h2⟩
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, h2, fun _ ↦ ⟨htf' _, htf' _, htf' _⟩⟩
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  unfold selectiveTrace
  rw [hmat]

/-- Reversing a length-`ℓ` externally `ℓ`-tangle-free nomadic walk gives an externally
`ℓ`-tangle-free nomadic walk with reversed endpoints. -/
private theorem tangleFreeNomadic_transpose_apply {r c n : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ j, (A j).IsSymm)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (ℓ : ℕ)
    (d₀ dℓ : InstanceDart (n := n) A) :
    (tangleFreeNomadic A H ξ ℓ)ᵀ d₀ dℓ =
      ∑ w : Fin (ℓ + 1) → InstanceDart (n := n) A,
        @ite ℝ (w 0 = d₀.rev hA ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = dℓ.rev hA ∧
            IsExternallyTFNomadicWalk H ℓ w)
          (Classical.propDecidable _)
          (∏ t : Fin ℓ, (w t.castSucc).weight ξ)
          0 := by
  classical
  rw [Matrix.transpose_apply]
  unfold tangleFreeNomadic
  simp only [Matrix.of_apply]
  let revWalk : (Fin (ℓ + 1) → InstanceDart (n := n) A) ≃
      (Fin (ℓ + 1) → InstanceDart (n := n) A) :=
    { toFun := fun w t ↦ (w ⟨ℓ - t.1, by omega⟩).rev hA
      invFun := fun w t ↦ (w ⟨ℓ - t.1, by omega⟩).rev hA
      left_inv := fun w ↦ funext fun t ↦ by
        simp only [InstanceDart.rev_rev]
        congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun w ↦ funext fun t ↦ by
        simp only [InstanceDart.rev_rev]
        congr 1; apply Fin.ext; dsimp; omega }
  rw [← Equiv.sum_comp revWalk]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hrev_src := fun d ↦ InstanceDart.rev_srcVertex hA d H
  have hrev_tgt := fun d ↦ InstanceDart.rev_tgtVertex hA d H
  have hiff : (revWalk w 0 = dℓ ∧ revWalk w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = d₀ ∧
        IsExternallyTFNomadicWalk H ℓ (revWalk w)) ↔
      (w 0 = d₀.rev hA ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = dℓ.rev hA ∧
        IsExternallyTFNomadicWalk H ℓ w) := by
    have h0 : revWalk w 0 = dℓ ↔ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = dℓ.rev hA := by
      simp only [revWalk, Equiv.coe_fn_mk, Fin.val_zero, Nat.sub_zero]
      constructor
      · intro h; rw [← h, InstanceDart.rev_rev]
      · intro h; rw [h, InstanceDart.rev_rev]
    have hℓ : revWalk w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = d₀ ↔ w 0 = d₀.rev hA := by
      simp only [revWalk, Equiv.coe_fn_mk, Nat.sub_self]
      constructor
      · intro h; rw [← h, InstanceDart.rev_rev]; rfl
      · intro h; rw [show (⟨0, _⟩ : Fin (ℓ + 1)) = 0 from rfl, h, InstanceDart.rev_rev]
    have hnb : (∀ t : Fin ℓ, (revWalk w t.castSucc).tgtVertex H = (revWalk w t.succ).srcVertex H ∧
          (revWalk w t.castSucc).grp ≠ (revWalk w t.succ).grp) ↔
        (∀ t : Fin ℓ, (w t.castSucc).tgtVertex H = (w t.succ).srcVertex H ∧
          (w t.castSucc).grp ≠ (w t.succ).grp) := by
      constructor
      · intro h t
        have ht := h ⟨ℓ - 1 - t.1, by omega⟩
        simp only [revWalk, Equiv.coe_fn_mk, hrev_tgt, hrev_src, Fin.val_castSucc,
          Fin.val_succ] at ht
        have hi1 : (⟨ℓ - (ℓ - 1 - t.1), by omega⟩ : Fin (ℓ + 1)) = t.succ :=
          Fin.ext (by dsimp; omega)
        have hi2 : (⟨ℓ - (ℓ - 1 - t.1 + 1), by omega⟩ : Fin (ℓ + 1)) = t.castSucc :=
          Fin.ext (by dsimp; omega)
        rw [hi1, hi2] at ht
        exact ⟨ht.1.symm, ht.2.symm⟩
      · intro h t
        have ht := h ⟨ℓ - 1 - t.1, by omega⟩
        simp only [revWalk, Equiv.coe_fn_mk, hrev_tgt, hrev_src, Fin.val_castSucc, Fin.val_succ]
        have hi1 : (⟨ℓ - t.1, by omega⟩ : Fin (ℓ + 1)) = (⟨ℓ - 1 - t.1, by omega⟩ : Fin ℓ).succ :=
          Fin.ext (by dsimp; omega)
        have hi2 : (⟨ℓ - (t.1 + 1), by omega⟩ : Fin (ℓ + 1)) =
            (⟨ℓ - 1 - t.1, by omega⟩ : Fin ℓ).castSucc := Fin.ext (by dsimp; omega)
        rw [hi1, hi2]
        exact ⟨ht.1.symm, ht.2.symm⟩
    have htf : (∀ t : Fin (ℓ + 1),
          IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inl ((revWalk w t).srcVertex H)) ∧
          IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inr ((revWalk w t).grp, (revWalk w t).copy)) ∧
          IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inl ((revWalk w t).tgtVertex H))) ↔
        (∀ t : Fin (ℓ + 1),
          IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inl ((w t).srcVertex H)) ∧
          IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inr ((w t).grp, (w t).copy)) ∧
          IsVertexTangleFree H.bipartiteGraph ℓ (Sum.inl ((w t).tgtVertex H))) := by
      constructor
      · intro h t
        have ht := h ⟨ℓ - t.1, by omega⟩
        have hi : (⟨ℓ - (ℓ - t.1), by omega⟩ : Fin (ℓ + 1)) = t := Fin.ext (by dsimp; omega)
        simp only [revWalk, Equiv.coe_fn_mk, hrev_src, hrev_tgt, hi] at ht
        exact ⟨ht.2.2, ht.2.1, ht.1⟩
      · intro h t
        have ht := h ⟨ℓ - t.1, by omega⟩
        simp only [revWalk, Equiv.coe_fn_mk, hrev_src, hrev_tgt]
        exact ⟨ht.2.2, ht.2.1, ht.1⟩
    unfold IsExternallyTFNomadicWalk
    rw [h0, hℓ, hnb, htf]
    tauto
  have hprod : ∏ t : Fin ℓ, (revWalk w t.succ).weight ξ = ∏ t : Fin ℓ, (w t.castSucc).weight ξ := by
    let revFin : Fin ℓ ≃ Fin ℓ :=
      { toFun := fun t ↦ ⟨ℓ - 1 - t.1, by omega⟩
        invFun := fun t ↦ ⟨ℓ - 1 - t.1, by omega⟩
        left_inv := fun t ↦ Fin.ext (by dsimp; omega)
        right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp revFin]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [revWalk, revFin, Equiv.coe_fn_mk, InstanceDart.rev_weight]
    congr 2
    apply Fin.ext; dsimp; omega
  split_ifs with h1 h2 h3
  · exact hprod
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

/-- Trace of an alternating `2k`-fold product `(M₀ * M₁)^k` (`k ≥ 1`) expanded over `2k` indices. -/
private theorem trace_mul_pow_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (M₀ M₁ : Matrix α α ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace ((M₀ * M₁) ^ k) =
      ∑ d : Fin (2 * k) → α,
        ∏ s : Fin (2 * k),
          (if s.1 % 2 = 0 then M₀ else M₁) (d s)
            (d ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hpow : ∀ (m : ℕ) (a b : α),
      ((M₀ * M₁) ^ m) a b =
        ∑ d : Fin (2 * m + 1) → α,
          if d 0 = a ∧ d ⟨2 * m, by omega⟩ = b then
            ∏ s : Fin (2 * m), (if s.1 % 2 = 0 then M₀ else M₁) (d s.castSucc) (d s.succ)
          else 0 := by
    intro m
    induction m with
    | zero =>
        intro a b
        let huniq : (Fin 1 → α) ≃ α :=
          { toFun := fun f ↦ f 0, invFun := fun x _ ↦ x,
            left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl,
            right_inv := fun _ ↦ rfl }
        rw [pow_zero, Matrix.one_apply, ← Equiv.sum_comp huniq.symm]
        by_cases h : a = b
        · subst h
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single a]
          · simp [huniq]
          · intro x _ hne; simp [huniq, hne]
          · intro h; exact absurd (Finset.mem_univ a) h
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
          symm
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hnot : ¬ (x = a ∧ x = b) := fun h' ↦ h (h'.1.symm.trans h'.2)
          simp only [huniq, Equiv.coe_fn_symm_mk]
          exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot
    | succ m ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, ih, Finset.sum_mul, Finset.mul_sum]
        let eqv : (Fin (2 * (m + 1) + 1) → α) ≃ (Fin (2 * m + 1) → α) × α × α :=
          { toFun := fun f ↦ (fun i ↦ f ⟨i.1, by omega⟩,
              f ⟨2 * m + 1, by omega⟩, f ⟨2 * m + 2, by omega⟩)
            invFun := fun p i ↦
              if h1 : i.1 < 2 * m + 1 then p.1 ⟨i.1, h1⟩
              else if i.1 = 2 * m + 1 then p.2.1 else p.2.2
            left_inv := fun f ↦ funext fun i ↦ by
              by_cases h1 : i.1 < 2 * m + 1
              · simp [h1]
              · by_cases h2 : i.1 = 2 * m + 1
                · simp only [h1, ↓reduceDIte]
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
                  congr 1; exact Fin.ext h2.symm
                · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
                  congr 1; apply Fin.ext; have := i.isLt; dsimp; omega
            right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
              (Prod.ext (by simp) (by simp)) }
        rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have h1 : (∑ x : α, ∑ f : Fin (2 * m + 1) → α, ∑ y : α,
              (if f 0 = a ∧ f ⟨2 * m, by omega⟩ = x then
                ∏ s : Fin (2 * m), (if s.1 % 2 = 0 then M₀ else M₁) (f s.castSucc) (f s.succ)
              else 0) * (M₀ x y * M₁ y b)) =
            ∑ f : Fin (2 * m + 1) → α, ∑ y : α,
              (if f 0 = a then
                (∏ s : Fin (2 * m), (if s.1 % 2 = 0 then M₀ else M₁) (f s.castSucc) (f s.succ)) *
                  M₀ (f ⟨2 * m, by omega⟩) y * M₁ y b
              else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single (f ⟨2 * m, by omega⟩)]
          · simp only [and_true]; split_ifs <;> ring
          · intro x _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · have h0 : (0 : ℕ) < 2 * m + 1 := Nat.succ_pos _
          have hend : (if h : 2 * (m + 1) < 2 * m + 1 then f ⟨2 * (m + 1), h⟩
              else if 2 * (m + 1) = 2 * m + 1 then y else b) = b := by
            have h1 : ¬ 2 * (m + 1) < 2 * m + 1 := by omega
            have h2 : 2 * (m + 1) ≠ 2 * m + 1 := by omega
            simp [h1, h2]
          simp only [eqv, Equiv.coe_fn_symm_mk, Fin.val_zero, h0, ↓reduceDIte, hend, and_true]
          have hf0 : f ⟨0, h0⟩ = f 0 := rfl
          rw [hf0]
          split_ifs with hfa
          · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Fin.prod_univ_castSucc,
              Fin.prod_univ_castSucc]
            have hprod_pref :
                (∏ x : Fin (2 * m),
                  (if x.1 % 2 = 0 then M₀ else M₁)
                    (if h1 : x.1 < 2 * m + 1 then f ⟨x.1, h1⟩
                      else if x.1 = 2 * m + 1 then y else b)
                    (if h1 : x.1 + 1 < 2 * m + 1 then f ⟨x.1 + 1, h1⟩
                      else if x.1 + 1 = 2 * m + 1 then y else b)) =
                ∏ s : Fin (2 * m), (if s.1 % 2 = 0 then M₀ else M₁) (f s.castSucc) (f s.succ) := by
              refine Finset.prod_congr rfl fun x _ ↦ ?_
              have hx1 : x.1 < 2 * m + 1 := by omega
              have hx2 : x.1 + 1 < 2 * m + 1 := by omega
              simp only [hx1, hx2, ↓reduceDIte]; rfl
            have hstep1 :
                (if (2 * m) % 2 = 0 then M₀ else M₁)
                  (if h1 : 2 * m < 2 * m + 1 then f ⟨2 * m, h1⟩
                    else if 2 * m = 2 * m + 1 then y else b)
                  (if h1 : 2 * m + 1 < 2 * m + 1 then f ⟨2 * m + 1, h1⟩
                    else if 2 * m + 1 = 2 * m + 1 then y else b) =
                M₀ (f ⟨2 * m, by omega⟩) y := by
              have hm2 : (2 * m) % 2 = 0 := by omega
              simp [hm2]
            have hstep2 :
                (if (2 * m + 1) % 2 = 0 then M₀ else M₁)
                  (if h1 : 2 * m + 1 < 2 * m + 1 then f ⟨2 * m + 1, h1⟩
                    else if 2 * m + 1 = 2 * m + 1 then y else b)
                  (if h1 : 2 * m + 2 < 2 * m + 1 then f ⟨2 * m + 2, h1⟩
                    else if 2 * m + 2 = 2 * m + 1 then y else b) =
                M₁ y b := by
              have hn1 : ¬ 2 * m + 2 < 2 * m + 1 := by omega
              simp [hn1]
            simpa only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] using
              (congr_arg₂ (· * ·) (congr_arg₂ (· * ·) hprod_pref hstep1) hstep2).symm
          · rfl
        · intro z _ hne
          simp only [eqv, Equiv.coe_fn_symm_mk]
          have h1 : ¬ 2 * (m + 1) < 2 * m + 1 := by omega
          have h2 : 2 * (m + 1) ≠ 2 * m + 1 := by omega
          simp [h1, h2, hne]
        · intro h; exact absurd (Finset.mem_univ b) h
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hpow k]
  let eqvC : (Fin (2 * k + 1) → α) ≃ (Fin (2 * k) → α) × α :=
    { toFun := fun f ↦ (fun i ↦ f i.castSucc, f ⟨2 * k, by omega⟩)
      invFun := fun p i ↦ if h : i.1 < 2 * k then p.1 ⟨i.1, h⟩ else p.2
      left_inv := fun f ↦ funext fun i ↦ by
        by_cases h : i.1 < 2 * k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; have := i.isLt; dsimp; omega
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.isLt]) (by simp) }
  simp_rw [← Equiv.sum_comp eqvC.symm, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_eq_single (d 0)]
  · rw [Finset.sum_eq_single (d 0)]
    · have hk0 : (0 : ℕ) < 2 * k := by omega
      simp only [eqvC, Equiv.coe_fn_symm_mk, Fin.val_zero, hk0, lt_self_iff_false, ↓reduceDIte]
      have hd0 : d ⟨0, hk0⟩ = d 0 := rfl
      rw [hd0]
      simp only [and_self, ↓reduceIte]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hs1 : s.castSucc.1 < 2 * k := s.isLt
      simp only [hs1, ↓reduceDIte]
      by_cases hs2 : s.1 + 1 < 2 * k
      · have hs2' : s.succ.1 < 2 * k := hs2
        have hmod : (s.1 + 1) % (2 * k) = s.1 + 1 := Nat.mod_eq_of_lt hs2
        simp only [hs2', ↓reduceDIte, hmod]; rfl
      · have hs2' : ¬ s.succ.1 < 2 * k := hs2
        have hmod : (s.1 + 1) % (2 * k) = 0 := by
          have : s.1 + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
        simp only [hs2', ↓reduceDIte, hmod]; rfl
    · intro z _ hne; simp [eqvC, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ hne
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hk0 : 0 < 2 * k := by omega
    simp [eqvC, hk0, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Equations (12)–(14)**: Exact expansion of the selective trace `S` as the signed sum over
all `(2k × 2ℓ)`-nonbacktracking `A`-linkages in `H` that are externally `ℓ`-tangle-free. -/
theorem selectiveTrace_eq_sum_linkages {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ j, (A j).IsSymm)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    selectiveTrace A H ξ k ℓ =
      ∑ C : Linkage A n k ℓ,
        @ite ℝ (C.inLift H ∧ C.isExternallyTangleFree H) (Classical.propDecidable _)
          (C.weight ξ) 0 := by
  classical
  have hk2 : 0 < 2 * k := by omega
  unfold selectiveTrace
  rw [trace_mul_pow_eq_sum (tangleFreeNomadic A H ξ ℓ) (tangleFreeNomadic A H ξ ℓ)ᵀ hk]
  let M (s : Fin (2 * k)) :=
    if s.1 % 2 = 0 then tangleFreeNomadic A H ξ ℓ else (tangleFreeNomadic A H ξ ℓ)ᵀ
  let segStart (d : Fin (2 * k) → InstanceDart (n := n) A) (s : Fin (2 * k)) :
      InstanceDart (n := n) A :=
    if s.1 % 2 = 0 then d s else (d s).rev hA
  let segEnd (d : Fin (2 * k) → InstanceDart (n := n) A) (s : Fin (2 * k)) :
      InstanceDart (n := n) A :=
    let s' : Fin (2 * k) := ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩
    if s.1 % 2 = 0 then d s' else (d s').rev hA
  let segWt (s : Fin (2 * k)) (w : Fin (ℓ + 1) → InstanceDart (n := n) A) : ℝ :=
    if s.1 % 2 = 0 then ∏ t : Fin ℓ, (w t.succ).weight ξ
    else ∏ t : Fin ℓ, (w t.castSucc).weight ξ
  have hM_eq : ∀ (d : Fin (2 * k) → InstanceDart (n := n) A) (s : Fin (2 * k)),
      M s (d s) (d ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩) =
        ∑ w : Fin (ℓ + 1) → InstanceDart (n := n) A,
          if w 0 = segStart d s ∧ w ⟨ℓ, Nat.lt_succ_self ℓ⟩ = segEnd d s ∧
              IsExternallyTFNomadicWalk H ℓ w
          then segWt s w else 0 := by
    intro d s
    by_cases hev : s.1 % 2 = 0
    · simp only [M, segStart, segEnd, segWt, hev, ↓reduceIte]
      unfold tangleFreeNomadic
      simp only [Matrix.of_apply]
    · simp only [M, segStart, segEnd, segWt, hev, ↓reduceIte]
      rw [tangleFreeNomadic_transpose_apply hA H ξ ℓ]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  change (∑ d : Fin (2 * k) → InstanceDart (n := n) A,
      ∏ s : Fin (2 * k), M s (d s) (d ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩)) = _
  simp_rw [hM_eq, Fintype.prod_sum]
  rw [Finset.sum_comm]
  let IsGoodW (W : Fin (2 * k) → Fin (ℓ + 1) → InstanceDart (n := n) A) : Prop :=
    (∀ s : Fin (2 * k), IsExternallyTFNomadicWalk H ℓ (W s)) ∧
    (∀ s : Fin (2 * k),
      W ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩ 0 = (W s ⟨ℓ, Nat.lt_succ_self ℓ⟩).rev hA)
  have hsum_d : ∀ W : Fin (2 * k) → Fin (ℓ + 1) → InstanceDart (n := n) A,
      (∑ d : Fin (2 * k) → InstanceDart (n := n) A,
        ∏ s : Fin (2 * k),
          if W s 0 = segStart d s ∧ W s ⟨ℓ, Nat.lt_succ_self ℓ⟩ = segEnd d s ∧
              IsExternallyTFNomadicWalk H ℓ (W s)
          then segWt s (W s) else 0) =
      if IsGoodW W then ∏ s : Fin (2 * k), segWt s (W s) else 0 := by
    intro W
    let d₀ : Fin (2 * k) → InstanceDart (n := n) A := fun s ↦
      if s.1 % 2 = 0 then W s 0 else (W s 0).rev hA
    have hpar_next : ∀ s : Fin (2 * k),
        ((s.1 + 1) % (2 * k)) % 2 = 0 ↔ s.1 % 2 ≠ 0 := by
      intro s
      by_cases hlt : s.1 + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : s.1 + 1 = 2 * k := by omega
        rw [heq, Nat.mod_self]; omega
    have hmatch_iff : ∀ d : Fin (2 * k) → InstanceDart (n := n) A,
        (∀ s : Fin (2 * k), W s 0 = segStart d s ∧ W s ⟨ℓ, Nat.lt_succ_self ℓ⟩ = segEnd d s ∧
          IsExternallyTFNomadicWalk H ℓ (W s)) ↔ (d = d₀ ∧ IsGoodW W) := by
      intro d
      constructor
      · intro h
        have hd_eq : d = d₀ := funext fun s ↦ by
          have hs := (h s).1
          by_cases hev : s.1 % 2 = 0
          · simp only [d₀, segStart, hev, ↓reduceIte] at hs ⊢; exact hs.symm
          · simp only [d₀, segStart, hev, ↓reduceIte] at hs ⊢
            rw [hs, InstanceDart.rev_rev]
        refine ⟨hd_eq, fun s ↦ (h s).2.2, fun s ↦ ?_⟩
        let s' : Fin (2 * k) := ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩
        have hs1 := (h s).2.1
        have hs2 := (h s').1
        by_cases hev : s.1 % 2 = 0
        · have hodd : s'.1 % 2 ≠ 0 := fun h' ↦ ((hpar_next s).mp h') hev
          simp only [segEnd, hev, ↓reduceIte] at hs1
          simp only [segStart, hodd, ↓reduceIte] at hs2
          rw [hs2, ← hs1]
        · have hev' : s'.1 % 2 = 0 := (hpar_next s).mpr hev
          simp only [segEnd, hev, ↓reduceIte] at hs1
          simp only [segStart, hev', ↓reduceIte] at hs2
          rw [hs2, hs1, InstanceDart.rev_rev]
      · rintro ⟨rfl, htf, hspur⟩ s
        refine ⟨?_, ?_, htf s⟩
        · by_cases hev : s.1 % 2 = 0
          · simp [segStart, d₀, hev]
          · simp [segStart, d₀, hev, InstanceDart.rev_rev]
        · have hsp := hspur s
          by_cases hev : s.1 % 2 = 0
          · have hodd : ((s.1 + 1) % (2 * k)) % 2 ≠ 0 := fun h' ↦ ((hpar_next s).mp h') hev
            simp only [segEnd, d₀, hev, hodd, ↓reduceIte, hsp, InstanceDart.rev_rev]
          · have hev' : ((s.1 + 1) % (2 * k)) % 2 = 0 := (hpar_next s).mpr hev
            simp only [segEnd, d₀, hev, hev', ↓reduceIte, hsp, InstanceDart.rev_rev]
    have hprod_ite : ∀ d : Fin (2 * k) → InstanceDart (n := n) A,
        (∏ s : Fin (2 * k),
          if W s 0 = segStart d s ∧ W s ⟨ℓ, Nat.lt_succ_self ℓ⟩ = segEnd d s ∧
              IsExternallyTFNomadicWalk H ℓ (W s)
          then segWt s (W s) else 0) =
        if d = d₀ ∧ IsGoodW W then ∏ s : Fin (2 * k), segWt s (W s) else 0 := by
      intro d
      by_cases h : d = d₀ ∧ IsGoodW W
      · have hall := (hmatch_iff d).mpr h
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hall s) hc]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        have hnot : ¬ ∀ s, W s 0 = segStart d s ∧ W s ⟨ℓ, Nat.lt_succ_self ℓ⟩ = segEnd d s ∧
            IsExternallyTFNomadicWalk H ℓ (W s) := mt (hmatch_iff d).mp h
        push Not at hnot
        obtain ⟨s₀, hs₀⟩ := hnot
        refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
        exact ite_eq_right_iff.mpr fun hc ↦ False.elim (hs₀ hc.1 hc.2.1 hc.2.2)
    simp_rw [hprod_ite]
    by_cases hg : IsGoodW W
    · rw [Finset.sum_eq_single d₀]
      · simp [hg]
      · intro d _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ d₀) h
    · simp [hg]
  simp_rw [hsum_d]
  have hwt_cancel : ∀ W : Fin (2 * k) → Fin (ℓ + 1) → InstanceDart (n := n) A,
      IsGoodW W →
      (∏ s : Fin (2 * k), segWt s (W s)) =
        ∏ s : Fin (2 * k), ∏ t : Fin (ℓ - 1), (W s ⟨t.1 + 1, by omega⟩).weight ξ := by
    intro W hW
    have hsq1 : ∀ d : InstanceDart (n := n) A, (d.weight ξ) ^ 2 = 1 := fun d ↦ by
      rw [InstanceDart.weight_eq, signedAtomWeight_eq]
      have hAsq : (A d.grp d.src d.tgt) ^ 2 = 1 := by
        rcases (isPmOneMatrix_iff.mp (hpm d.grp)) d.src d.tgt with h0 | h1 | hm1
        · exact absurd h0 d.nonzero
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
      have h1 : (((ξ (d.grp, d.copy) d.src : ℤ) : ℝ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (ξ (d.grp, d.copy) d.src) with h | h <;> simp [h]
      have h2 : (((ξ (d.grp, d.copy) d.tgt : ℤ) : ℝ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (ξ (d.grp, d.copy) d.tgt) with h | h <;> simp [h]
      rw [mul_pow, mul_pow, h1, h2, hAsq]
      norm_num
    let pairEqv : Fin (2 * k) ≃ Fin k × Fin 2 :=
      { toFun := fun s ↦ (⟨s.1 / 2, by omega⟩, ⟨s.1 % 2, by omega⟩)
        invFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
        left_inv := fun s ↦ Fin.ext (by dsimp; omega)
        right_inv := fun p ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
    rw [← Equiv.prod_comp pairEqv.symm, Fintype.prod_prod_type]
    symm
    rw [← Equiv.prod_comp pairEqv.symm, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp only [Fin.prod_univ_two, pairEqv, Equiv.coe_fn_symm_mk, Fin.val_zero, Fin.val_one]
    have hev : (2 * m.1 + 0) % 2 = 0 := by omega
    have hodd : (2 * m.1 + 1) % 2 ≠ 0 := by omega
    simp only [segWt, hev, hodd, ↓reduceIte]
    have hsplit_ev : (∏ t : Fin ℓ, (W ⟨2 * m.1 + 0, by omega⟩ t.succ).weight ξ) =
        (∏ t : Fin (ℓ - 1), (W ⟨2 * m.1 + 0, by omega⟩ ⟨t.1 + 1, by omega⟩).weight ξ) *
          (W ⟨2 * m.1 + 0, by omega⟩ ⟨ℓ, Nat.lt_succ_self ℓ⟩).weight ξ := by
      have hℓeq : ℓ = (ℓ - 1) + 1 := by omega
      have h := Fin.prod_univ_castSucc (n := ℓ - 1)
        (f := fun t : Fin ((ℓ - 1) + 1) ↦ (W ⟨2 * m.1 + 0, by omega⟩ ⟨t.1 + 1, by omega⟩).weight ξ)
      have hl : (∏ t : Fin ℓ, (W ⟨2 * m.1 + 0, by omega⟩ t.succ).weight ξ) =
          ∏ t : Fin ((ℓ - 1) + 1), (W ⟨2 * m.1 + 0, by omega⟩ ⟨t.1 + 1, by omega⟩).weight ξ := by
        let e : Fin ℓ ≃ Fin ((ℓ - 1) + 1) := finCongr hℓeq
        rw [← Equiv.prod_comp e.symm]
        refine Finset.prod_congr rfl fun t _ ↦ by rfl
      rw [hl, h]
      have hlast_eq : (⟨(Fin.last (ℓ - 1)).1 + 1, by omega⟩ : Fin (ℓ + 1)) =
          ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp; omega)
      rw [hlast_eq]; rfl
    have hsplit_odd : (∏ t : Fin ℓ, (W ⟨2 * m.1 + 1, by omega⟩ t.castSucc).weight ξ) =
        (W ⟨2 * m.1 + 1, by omega⟩ 0).weight ξ *
          (∏ t : Fin (ℓ - 1), (W ⟨2 * m.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩).weight ξ) := by
      have hℓeq : ℓ = (ℓ - 1) + 1 := by omega
      have h := Fin.prod_univ_succ (n := ℓ - 1)
        (f := fun t : Fin ((ℓ - 1) + 1) ↦ (W ⟨2 * m.1 + 1, by omega⟩ ⟨t.1, by omega⟩).weight ξ)
      have hl : (∏ t : Fin ℓ, (W ⟨2 * m.1 + 1, by omega⟩ t.castSucc).weight ξ) =
          ∏ t : Fin ((ℓ - 1) + 1), (W ⟨2 * m.1 + 1, by omega⟩ ⟨t.1, by omega⟩).weight ξ := by
        let e : Fin ℓ ≃ Fin ((ℓ - 1) + 1) := finCongr hℓeq
        rw [← Equiv.prod_comp e.symm]
        refine Finset.prod_congr rfl fun t _ ↦ by rfl
      rw [hl, h]; rfl
    rw [hsplit_ev, hsplit_odd]
    have hspur_m : (W ⟨2 * m.1 + 1, by omega⟩ 0).weight ξ =
        (W ⟨2 * m.1 + 0, by omega⟩ ⟨ℓ, Nat.lt_succ_self ℓ⟩).weight ξ := by
      have hsp := hW.2 ⟨2 * m.1 + 0, by omega⟩
      have hmod : (2 * m.1 + 0 + 1) % (2 * k) = 2 * m.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have heq : W ⟨2 * m.1 + 1, by omega⟩ 0 =
          (W ⟨2 * m.1 + 0, by omega⟩ ⟨ℓ, Nat.lt_succ_self ℓ⟩).rev hA := by
        simpa [hmod] using hsp
      rw [heq, InstanceDart.rev_weight]
    rw [hspur_m]
    have hsq := hsq1 (W ⟨2 * m.1 + 0, by omega⟩ ⟨ℓ, Nat.lt_succ_self ℓ⟩)
    linear_combination
      -(∏ t : Fin (ℓ - 1), (W ⟨2 * m.1 + 0, by omega⟩ ⟨t.1 + 1, by omega⟩).weight ξ) *
      (∏ t : Fin (ℓ - 1), (W ⟨2 * m.1 + 1, by omega⟩ ⟨t.1 + 1, by omega⟩).weight ξ) * hsq
  rw [← Finset.sum_filter,
    show (∑ C : Linkage A n k ℓ,
        @ite ℝ (C.inLift H ∧ C.isExternallyTangleFree H) (Classical.propDecidable _)
          (C.weight ξ) 0) =
      ∑ C : Linkage A n k ℓ, if C.inLift H ∧ C.isExternallyTangleFree H then C.weight ξ else 0 from
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl,
    ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun W hW ↦
      have hW' : IsGoodW W := (Finset.mem_filter.mp hW).2
      { varVert := fun s t ↦
          if h : t.1 < ℓ + 1 then (W s ⟨t.1, h⟩).srcVertex H
          else (W s ⟨ℓ, Nat.lt_succ_self ℓ⟩).tgtVertex H
        conVert := fun s t ↦ ((W s t).grp, (W s t).copy)
        atom_adj := fun s t ↦ by
          have ht1 : t.1 < ℓ + 1 := t.isLt
          simp only [Fin.val_castSucc, ht1, ↓reduceDIte]
          by_cases ht2 : t.1 + 1 < ℓ + 1
          · simp only [Fin.val_succ, ht2, ↓reduceDIte]
            have hstep := (hW'.1 s).1 ⟨t.1, by omega⟩
            have h1 : (W s ⟨t.1 + 1, ht2⟩).srcVertex H = (W s t).tgtVertex H := hstep.1.symm
            have hfst := congr_arg Prod.fst h1
            simp only [InstanceDart.srcVertex_eq, InstanceDart.tgtVertex_eq] at hfst ⊢
            rw [hfst]; exact (W s t).nonzero
          · simp only [Fin.val_succ, ht2, ↓reduceDIte]
            have hteq : t = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
            subst hteq
            simp only [InstanceDart.srcVertex_eq, InstanceDart.tgtVertex_eq]
            exact (W s ⟨ℓ, Nat.lt_succ_self ℓ⟩).nonzero
        nb_var := fun s t ↦ ((hW'.1 s).1 t).2
        spur_var0 := fun s _ ↦ by
          have h0 : (0 : ℕ) < ℓ + 1 := Nat.succ_pos ℓ
          have hn : ¬ (ℓ + 1 < ℓ + 1) := lt_irrefl _
          simp only [Fin.val_zero, h0, hn, ↓reduceDIte]
          have hsp := hW'.2 s
          change (W ⟨(s.1 + 1) % (2 * k), _⟩ 0).srcVertex H = _
          rw [hsp, InstanceDart.rev_srcVertex]
        spur_con := fun s _ ↦ by
          have hsp := hW'.2 s
          change ((W ⟨(s.1 + 1) % (2 * k), _⟩ 0).grp, (W ⟨(s.1 + 1) % (2 * k), _⟩ 0).copy) = _
          rw [hsp]; rfl
        spur_var1 := fun s _ ↦ by
          have h1 : 1 < ℓ + 1 := by omega
          have hℓ' : ℓ < ℓ + 1 := Nat.lt_succ_self ℓ
          simp only [h1, hℓ', ↓reduceDIte]
          have hstep := (hW'.1 ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩).1 ⟨0, by omega⟩
          have hsp := hW'.2 s
          have h2 : (W ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩ ⟨1, h1⟩).srcVertex H =
              (W ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩ 0).tgtVertex H := hstep.1.symm
          rw [h2, hsp, InstanceDart.rev_tgtVertex] })
    ?_ ?_ ?_ ?_
  · intro W hW
    have hW' : IsGoodW W := (Finset.mem_filter.mp hW).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
    · rw [Linkage.inLift_iff]
      intro s t
      have ht1 : t.castSucc.1 < ℓ + 1 := t.isLt
      simp only [ht1, ↓reduceDIte]
      refine ⟨by simp [InstanceDart.srcVertex_eq], ?_⟩
      by_cases ht2 : t.1 + 1 < ℓ + 1
      · simp only [Fin.val_succ, ht2, ↓reduceDIte]
        have hstep := (hW'.1 s).1 ⟨t.1, by omega⟩
        have heq : (W s ⟨t.1 + 1, ht2⟩).srcVertex H = (W s t).tgtVertex H := hstep.1.symm
        rw [heq]; simp [InstanceDart.tgtVertex_eq]
      · simp only [Fin.val_succ, ht2, ↓reduceDIte]
        have hteq : t = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
        subst hteq
        simp [InstanceDart.tgtVertex_eq]
    · rw [Linkage.isExternallyTangleFree_iff]
      intro v hv
      obtain ⟨s, t, rfl | rfl | rfl⟩ := (Linkage.mem_vertSet_iff _ v).mp hv
      · have ht1 : t.castSucc.1 < ℓ + 1 := t.isLt
        simp only [ht1, ↓reduceDIte]
        exact ((hW'.1 s).2 t).1
      · exact ((hW'.1 s).2 t).2.1
      · by_cases ht2 : t.succ.1 < ℓ + 1
        · simp only [ht2, ↓reduceDIte]
          exact ((hW'.1 s).2 ⟨t.1 + 1, ht2⟩).1
        · simp only [ht2, ↓reduceDIte]
          exact ((hW'.1 s).2 ⟨ℓ, Nat.lt_succ_self ℓ⟩).2.2
  · intro W₁ hW₁ W₂ hW₂ heq
    have hW₁' : IsGoodW W₁ := (Finset.mem_filter.mp hW₁).2
    have hW₂' : IsGoodW W₂ := (Finset.mem_filter.mp hW₂).2
    have hvar := congr_arg Linkage.varVert heq
    have hcon := congr_arg Linkage.conVert heq
    funext s t
    have hcf := congr_fun (congr_fun hcon s) t
    have hvf1 := congr_fun (congr_fun hvar s) t.castSucc
    have hvf2 := congr_fun (congr_fun hvar s) t.succ
    dsimp only at hcf hvf1 hvf2
    have ht1 : t.castSucc.1 < ℓ + 1 := t.isLt
    simp only [ht1, ↓reduceDIte] at hvf1
    have hgrp : (W₁ s t).grp = (W₂ s t).grp := congr_arg Prod.fst hcf
    have hcopy : (W₁ s t).copy = (W₂ s t).copy := congr_arg Prod.snd hcf
    have hsrc : (W₁ s t).src = (W₂ s t).src := by
      have := congr_arg Prod.fst hvf1
      simpa [InstanceDart.srcVertex_eq] using this
    have htgt : (W₁ s t).tgt = (W₂ s t).tgt := by
      by_cases ht2 : t.succ.1 < ℓ + 1
      · simp only [ht2, ↓reduceDIte] at hvf2
        have hs1 := ((hW₁'.1 s).1 ⟨t.1, by simp at ht2; omega⟩).1
        have hs2 := ((hW₂'.1 s).1 ⟨t.1, by simp at ht2; omega⟩).1
        have heq_t : (W₁ s t).tgtVertex H = (W₂ s t).tgtVertex H := hs1.trans (hvf2.trans hs2.symm)
        have := congr_arg Prod.fst heq_t
        simpa [InstanceDart.tgtVertex_eq] using this
      · simp only [ht2, ↓reduceDIte] at hvf2
        have hteq : t = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by
          have := t.isLt; simp only [Fin.val_succ] at ht2; dsimp; omega)
        subst hteq
        have := congr_arg Prod.fst hvf2
        simpa [InstanceDart.tgtVertex_eq] using this
    exact InstanceDart.ext hgrp hcopy hsrc htgt
  · intro C hC
    have hC' : C.inLift H ∧ C.isExternallyTangleFree H := (Finset.mem_filter.mp hC).2
    have hC_ext := (C.isExternallyTangleFree_iff H).mp hC'.2
    let W : Fin (2 * k) → Fin (ℓ + 1) → InstanceDart (n := n) A := fun s t ↦
      { grp := (C.conVert s t).1
        copy := (C.conVert s t).2
        src := (C.varVert s t.castSucc).1
        tgt := (C.varVert s t.succ).1
        nonzero := C.atom_adj s t }
    have hW_src : ∀ s t, (W s t).srcVertex H = C.varVert s t.castSucc := fun s t ↦ by
      have hin := ((C.inLift_iff H).mp hC'.1 s t).1
      rw [InstanceDart.srcVertex_eq]
      refine Prod.ext rfl ?_
      simp only [W, ← hin, Equiv.symm_apply_apply]
    have hW_tgt : ∀ s t, (W s t).tgtVertex H = C.varVert s t.succ := fun s t ↦ by
      have hin := ((C.inLift_iff H).mp hC'.1 s t).2
      rw [InstanceDart.tgtVertex_eq]
      refine Prod.ext rfl ?_
      simp only [W, ← hin, Equiv.symm_apply_apply]
    have hW_good : IsGoodW W := by
      refine ⟨fun s ↦ ⟨fun t ↦ ⟨?_, C.nb_var s t⟩, fun t ↦ ⟨?_, ?_, ?_⟩⟩, fun s ↦ ?_⟩
      · rw [hW_tgt, hW_src]; rfl
      · rw [hW_src]; exact hC_ext _ ((C.mem_vertSet_iff _).mpr ⟨s, t, Or.inl rfl⟩)
      · exact hC_ext _ ((C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩)
      · rw [hW_tgt]; exact hC_ext _ ((C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inr rfl)⟩)
      · have h0 := C.spur_var0 s hk2
        have hc := C.spur_con s hk2
        have h1 := C.spur_var1 s hk2
        exact InstanceDart.ext (congr_arg Prod.fst hc) (congr_arg Prod.snd hc)
          (congr_arg Prod.fst h0) (congr_arg Prod.fst h1)
    refine ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_good⟩, ?_⟩
    apply Linkage.ext
    · funext s t
      dsimp only
      by_cases ht : t.1 < ℓ + 1
      · simp only [ht, ↓reduceDIte, hW_src]; rfl
      · simp only [ht, ↓reduceDIte, hW_tgt]
        have hteq : t = ⟨ℓ + 1, by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
        rw [hteq]; rfl
    · funext s t; rfl
  · intro W hW
    have hW' : IsGoodW W := (Finset.mem_filter.mp hW).2
    rw [hwt_cancel W hW', Linkage.weight_eq]
    refine Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
    rw [InstanceDart.weight_eq]
    dsimp only
    have ht1 : t.1 + 1 < ℓ + 1 := by omega
    simp only [ht1, ↓reduceDIte]
    by_cases ht2 : t.1 + 2 < ℓ + 1
    · simp only [ht2, ↓reduceDIte]
      have hstep := (hW'.1 s).1 ⟨t.1 + 1, by omega⟩
      have heq : (W s ⟨t.1 + 2, ht2⟩).srcVertex H = (W s ⟨t.1 + 1, ht1⟩).tgtVertex H := hstep.1.symm
      have hfst := congr_arg Prod.fst heq
      simp only [InstanceDart.srcVertex_eq, InstanceDart.tgtVertex_eq] at hfst ⊢
      rw [hfst]
    · simp only [ht2, ↓reduceDIte]
      have hteq : t.1 + 1 = ℓ := by omega
      have hfin : (⟨t.1 + 1, ht1⟩ : Fin (ℓ + 1)) = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext hteq
      simp only [hfin, InstanceDart.srcVertex_eq, InstanceDart.tgtVertex_eq]

end Papers.lipics_stacs_2020_50
