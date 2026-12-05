module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2001_06272.PolyTools

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Ambiguity Matrix Power Lemma (`lemma:polymatrix`)

This module formalizes **Lemma 5.2** (`lemma:polymatrix`) of `arXiv:2001.06272`
over both `ℕ_{min,+}` (`polymatrix_minPlus`, `polymatrix_minPlus_fin`) and
`ℕ_{max,+}` (`polymatrix_maxPlus`, `polymatrix_maxPlus_fin`), via simple-path
skeleton compression on the antisymmetric transitive reachability graph guaranteed
by the EDA criterion (`no_nontrivial_cycle_of_polyAmbiguous`).
-/

public section

namespace Papers.arxiv_2001_06272

/-! ### Simple-Path Skeleton Decomposition and `lemma:polymatrix` (Min-Plus & Max-Plus) -/

section PolyMatrix

variable {α : Type*}

/-- Finite affine minimum envelope: for any nonempty finset `F` of `(slope, offset)` pairs,
`min_{(c,d) ∈ F} (c * j + d)` equals `c* * j + d*` for all `j ≥ d*`. -/
theorem exists_min_affine_eventually_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c d : ι → ℕ) :
    let cstar := s.inf' hs c
    let sMin := s.filter (fun x ↦ c x = cstar)
    ∃ (hsMin : sMin.Nonempty),
      let dstar := sMin.inf' hsMin d
      ∀ j ≥ dstar, s.inf' hs (fun x ↦ c x * j + d x) = cstar * j + dstar := by
  classical
  intro cstar sMin
  obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.exists_mem_eq_inf' hs c
  have hsMin : sMin.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀c.symm⟩⟩
  refine ⟨hsMin, fun j hj ↦ ?_⟩
  let dstar := sMin.inf' hsMin d
  apply le_antisymm
  · obtain ⟨x₁, hx₁, hx₁d⟩ := Finset.exists_mem_eq_inf' hsMin d
    have hx₁s : x₁ ∈ s := (Finset.mem_filter.mp hx₁).1
    have hx₁c : c x₁ = cstar := (Finset.mem_filter.mp hx₁).2
    have h1 : s.inf' hs (fun x ↦ c x * j + d x) ≤ c x₁ * j + d x₁ := Finset.inf'_le _ hx₁s
    rwa [hx₁c, ← hx₁d] at h1
  · refine Finset.le_inf' hs _ fun x hx ↦ ?_
    have hc_ge : cstar ≤ c x := Finset.inf'_le c hx
    rcases eq_or_lt_of_le hc_ge with hceq | hclt
    · have hxm : x ∈ sMin := Finset.mem_filter.mpr ⟨hx, hceq.symm⟩
      have hd_ge : dstar ≤ d x := Finset.inf'_le d hxm
      rw [← hceq]
      exact Nat.add_le_add_left hd_ge _
    · have hsucc : cstar + 1 ≤ c x := hclt
      calc
        cstar * j + dstar ≤ cstar * j + j := Nat.add_le_add_left hj _
        _ = (cstar + 1) * j := by ring
        _ ≤ c x * j := Nat.mul_le_mul_right j hsucc
        _ ≤ c x * j + d x := Nat.le_add_right _ _

/-- Finite affine maximum envelope: for any nonempty finset `F` of `(slope, offset)` pairs,
`max_{(c,d) ∈ F} (c * j + d)` equals `c* * j + d*` for all `j ≥ max_F d`. -/
theorem exists_max_affine_eventually_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c d : ι → ℕ) :
    let cstar := s.sup' hs c
    let sMax := s.filter (fun x ↦ c x = cstar)
    ∃ (hsMax : sMax.Nonempty),
      let dstar := sMax.sup' hsMax d
      ∀ j ≥ s.sup' hs d, s.sup' hs (fun x ↦ c x * j + d x) = cstar * j + dstar := by
  classical
  intro cstar sMax
  obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.exists_mem_eq_sup' hs c
  have hsMax : sMax.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀c.symm⟩⟩
  refine ⟨hsMax, fun j hj ↦ ?_⟩
  let dstar := sMax.sup' hsMax d
  apply le_antisymm
  · refine Finset.sup'_le hs _ fun x hx ↦ ?_
    have hc_le : c x ≤ cstar := Finset.le_sup' c hx
    rcases eq_or_lt_of_le hc_le with hceq | hclt
    · have hxm : x ∈ sMax := Finset.mem_filter.mpr ⟨hx, hceq⟩
      have hd_le : d x ≤ dstar := Finset.le_sup' d hxm
      rw [hceq]
      exact Nat.add_le_add_left hd_le _
    · have hsucc : c x + 1 ≤ cstar := hclt
      have hd_le_j : d x ≤ j := le_trans (Finset.le_sup' d hx) hj
      calc
        c x * j + d x ≤ c x * j + j := Nat.add_le_add_left hd_le_j _
        _ = (c x + 1) * j := by ring
        _ ≤ cstar * j := Nat.mul_le_mul_right j hsucc
        _ ≤ cstar * j + dstar := Nat.le_add_right _ _
  · obtain ⟨x₁, hx₁, hx₁d⟩ := Finset.exists_mem_eq_sup' hsMax d
    have hx₁s : x₁ ∈ s := (Finset.mem_filter.mp hx₁).1
    have hx₁c : c x₁ = cstar := (Finset.mem_filter.mp hx₁).2
    have h1 : c x₁ * j + d x₁ ≤ s.sup' hs (fun x ↦ c x * j + d x) :=
      Finset.le_sup' (f := fun x ↦ c x * j + d x) hx₁s
    rwa [hx₁c, ← hx₁d] at h1

/-- A walk of length `L` in a directed graph `R` on `Fin n` from `p` to `q`. -/
private def IsWalk {n : ℕ} (R : Fin n → Fin n → Prop) (L : ℕ) (p q : Fin n)
    (π : Fin (L + 1) → Fin n) : Prop :=
  π 0 = p ∧ π (Fin.last L) = q ∧ ∀ t : Fin L, R (π t.castSucc) (π t.succ)

/-- Additive weight of a length-`L` walk under edge weight function `w : Fin n → Fin n → ℕ`. -/
private def walkWt {n L : ℕ} (w : Fin n → Fin n → ℕ) (π : Fin (L + 1) → Fin n) : ℕ :=
  ∑ t : Fin L, w (π t.castSucc) (π t.succ)

/-- Valid simple-path skeleton `σ` (list of distinct states with consecutive `R`-edges). -/
private def IsSimpleSkeleton {n : ℕ} (R : Fin n → Fin n → Prop) (p q : Fin n)
    (σ : List (Fin n)) : Prop :=
  σ.Nodup ∧ σ.head? = some p ∧ σ.getLast? = some q ∧
    ∀ (i : ℕ) (h : i + 1 < σ.length), R (σ[i]'(by omega)) (σ[i + 1]'h)

/-- Sum of edge weights along a simple-path skeleton `σ`. -/
private def skelWt {n : ℕ} (w : Fin n → Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => w a b + skelWt w (b :: rest)

private theorem skelWt_eq_sum {n : ℕ} (w : Fin n → Fin n → ℕ) (σ : List (Fin n)) :
    skelWt w σ = ∑ i : Fin (σ.length - 1),
      w (σ[i.1]'(by omega)) (σ[i.1 + 1]'(by omega)) := by
  induction σ with
  | nil => simp [skelWt]
  | cons a tl ih =>
    cases tl with
    | nil => simp [skelWt]
    | cons b rest =>
      have hsum : (∑ i : Fin ((a :: b :: rest).length - 1),
          w ((a :: b :: rest)[i.1]'(by omega)) ((a :: b :: rest)[i.1 + 1]'(by omega))) =
          ∑ i : Fin ((b :: rest).length - 1 + 1),
            w ((a :: b :: rest)[i.1]'(by
                have := i.2; simp only [List.length_cons] at this ⊢; omega))
              ((a :: b :: rest)[i.1 + 1]'(by
                have := i.2; simp only [List.length_cons] at this ⊢; omega)) := by
        refine Finset.sum_equiv (finCongr (by simp)) (by simp) (fun i _ ↦ by simp)
      rw [hsum, Fin.sum_univ_succ, skelWt, ih]
      simp

/-- Compress consecutive duplicates from a nonempty list. -/
private def compress {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then compress (b :: rest) else a :: compress (b :: rest)

private theorem compress_head? {α : Type*} [DecidableEq α] (l : List α) :
    (compress l).head? = l.head? := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      simp only [compress]
      split_ifs with h
      · rw [ih]; simp [h]
      · simp

private theorem compress_getLast? {α : Type*} [DecidableEq α] (l : List α) :
    (compress l).getLast? = l.getLast? := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      simp only [compress]
      split_ifs with h
      · rw [ih]; simp
      · have hne : compress (b :: rest) ≠ [] := by
          intro hem
          have := compress_head? (b :: rest)
          rw [hem] at this; simp at this
        rw [List.getLast?_cons_of_ne_nil hne, ih]
        simp

private theorem compress_mem {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ compress l ↔ x ∈ l := by
  induction l with
  | nil => simp [compress]
  | cons a tl ih =>
    cases tl with
    | nil => simp [compress]
    | cons b rest =>
      simp only [compress]
      split_ifs with h
      · subst h; rw [ih]; simp
      · simp [ih]

private theorem compress_length_le {α : Type*} [DecidableEq α] (l : List α) :
    (compress l).length ≤ l.length := by
  induction l with
  | nil => simp [compress]
  | cons a tl ih =>
    cases tl with
    | nil => simp [compress]
    | cons b rest =>
      simp only [compress]
      split_ifs
      · exact le_trans ih (Nat.le_succ _)
      · exact Nat.succ_le_succ ih

private theorem adj_edges_tail {n : ℕ} {R : Fin n → Fin n → Prop} {a : Fin n} {tl : List (Fin n)}
    (hl : ∀ (i : ℕ) (h : i + 1 < (a :: tl).length),
      R ((a :: tl)[i]'(by omega)) ((a :: tl)[i + 1]'h)) :
    ∀ (i : ℕ) (h : i + 1 < tl.length), R (tl[i]'(by omega)) (tl[i + 1]'h) :=
  fun i h ↦ hl (i + 1) (Nat.succ_lt_succ h)

private theorem skelWt_cons_compress {n : ℕ} (w : Fin n → Fin n → ℕ)
    (a b : Fin n) (rest : List (Fin n)) :
    skelWt w (a :: compress (b :: rest)) = w a b + skelWt w (compress (b :: rest)) := by
  have hhead := compress_head? (b :: rest)
  have hne : compress (b :: rest) ≠ [] := by
    intro hem; rw [hem] at hhead; simp at hhead
  obtain ⟨hd, tl', hdecomp⟩ := List.exists_cons_of_ne_nil hne
  have hdb : hd = b := by
    rw [hdecomp] at hhead; exact Option.some.inj hhead
  rw [hdb] at hdecomp
  rw [hdecomp, skelWt]

private theorem compress_adj_edges {n : ℕ} (R : Fin n → Fin n → Prop) :
    ∀ (l : List (Fin n)),
      (∀ (i : ℕ) (h : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'h)) →
      ∀ (i : ℕ) (h : i + 1 < (compress l).length),
        R ((compress l)[i]'(by omega)) ((compress l)[i + 1]'h)
  | [], _ => fun _ h ↦ by simp [compress] at h
  | [_], _ => fun _ h ↦ by simp [compress] at h
  | a :: b :: rest, hl => by
    have htl := adj_edges_tail hl
    simp only [compress]
    split_ifs with hab
    · exact compress_adj_edges R (b :: rest) htl
    · intro i hi
      cases i with
      | zero =>
        have hhead := compress_head? (b :: rest)
        have hne : compress (b :: rest) ≠ [] := by
          intro hem; rw [hem] at hhead; simp at hhead
        have h0 : (compress (b :: rest))[0]'(List.length_pos_of_ne_nil hne) = b := by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne),
            ← List.head?_eq_getElem?, hhead]; rfl
        simpa [h0] using hl 0 (by simp)
      | succ i =>
        exact compress_adj_edges R (b :: rest) htl i (Nat.lt_of_succ_lt_succ hi)

private theorem reach_of_adj_edges {n : ℕ} {R : Fin n → Fin n → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) (m : List (Fin n))
    (hm : ∀ (i : ℕ) (h : i + 1 < m.length), R (m[i]'(by omega)) (m[i + 1]'h))
    (i j : ℕ) (hij : i < j) (hj : j < m.length) : R (m[i]'(by omega)) (m[j]'hj) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact hm i hj
  | succ d ih =>
    exact htrans _ _ _ (ih (by omega) (by omega)) (hm (i + d + 1) (by omega))

private theorem compress_nodup_of_poset {n : ℕ} (R : Fin n → Fin n → Prop)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hanti : ∀ a b, R a b → R b a → a = b) :
    ∀ (l : List (Fin n)),
      (∀ (i : ℕ) (h : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'h)) →
      (compress l).Nodup
  | [], _ => by simp [compress]
  | [_], _ => by simp [compress]
  | a :: b :: rest, hl => by
    have htl := adj_edges_tail hl
    simp only [compress]
    split_ifs with hab
    · exact compress_nodup_of_poset R htrans hanti (b :: rest) htl
    · rw [List.nodup_cons]
      refine ⟨?_, compress_nodup_of_poset R htrans hanti (b :: rest) htl⟩
      intro ha_mem
      rw [compress_mem] at ha_mem
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha_mem
      have habR : R a b := hl 0 (by simp)
      cases idx with
      | zero => exact hab hget.symm
      | succ idx' =>
        have hbaR : R b a := by
          simpa [hget] using reach_of_adj_edges htrans (b :: rest) htl 0 (idx' + 1)
            (Nat.succ_pos _) hidx
        exact hab (hanti a b habR hbaR)

/-- Key decomposition of walk weight along `compress`: `walkWt` splits into `skelWt (compress l)`
plus a sum of `l.length - (compress l).length` self-loop weights of vertices in `compress l`. -/
private theorem list_wt_decomp {n : ℕ} (R : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℕ) :
    ∀ (l : List (Fin n)),
      (∀ (i : ℕ) (h : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'h)) →
      (∀ c : ℕ, (∀ v ∈ compress l, R v v → c ≤ w v v) →
        skelWt w (compress l) + (l.length - (compress l).length) * c ≤ skelWt w l) ∧
      (∀ c : ℕ, (∀ v ∈ compress l, R v v → w v v ≤ c) →
        skelWt w l ≤ skelWt w (compress l) + (l.length - (compress l).length) * c) ∧
      ((compress l).length < l.length → ∃ v ∈ compress l, R v v)
  | [], _ => ⟨fun _ _ ↦ by simp [compress, skelWt], fun _ _ ↦ by simp [compress, skelWt],
      fun h ↦ by simp [compress] at h⟩
  | [_], _ => ⟨fun _ _ ↦ by simp [compress, skelWt], fun _ _ ↦ by simp [compress, skelWt],
      fun h ↦ by simp [compress] at h⟩
  | a :: b :: rest, hl => by
    have htl := adj_edges_tail hl
    obtain ⟨ih1, ih2, ih3⟩ := list_wt_decomp R w (b :: rest) htl
    have hle := compress_length_le (b :: rest)
    simp only [compress]
    split_ifs with hab
    · subst hab
      have haa : R a a := hl 0 (by simp)
      have hsub : (a :: a :: rest).length - (compress (a :: rest)).length =
          ((a :: rest).length - (compress (a :: rest)).length) + 1 := by
        simp only [List.length_cons] at hle ⊢; omega
      refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, fun _ ↦ ⟨a, compress_mem.mpr (by simp), haa⟩⟩
      · have hca : c ≤ w a a := hc a (compress_mem.mpr (by simp)) haa
        rw [hsub, Nat.add_mul, one_mul, skelWt]
        have hih := ih1 c hc; omega
      · have hca : w a a ≤ c := hc a (compress_mem.mpr (by simp)) haa
        rw [hsub, Nat.add_mul, one_mul, skelWt]
        have hih := ih2 c hc; omega
    · have hsub : (a :: b :: rest).length - (a :: compress (b :: rest)).length =
          (b :: rest).length - (compress (b :: rest)).length := by
        simp only [List.length_cons]; omega
      have hsk := skelWt_cons_compress w a b rest
      refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, fun hlt ↦ ?_⟩
      · have hih := ih1 c (fun v hv ↦ hc v (List.mem_cons_of_mem a hv))
        rw [hsub, hsk, skelWt]; omega
      · have hih := ih2 c (fun v hv ↦ hc v (List.mem_cons_of_mem a hv))
        rw [hsub, hsk, skelWt]; omega
      · have hlt' : (compress (b :: rest)).length < (b :: rest).length := by
          simp only [List.length_cons] at hlt ⊢; omega
        obtain ⟨v, hv, hrv⟩ := ih3 hlt'
        exact ⟨v, List.mem_cons_of_mem a hv, hrv⟩

/-- Insert `k` extra copies of `v` right at its first occurrence in `σ`. -/
private def inflateAt {n : ℕ} [DecidableEq (Fin n)] (v : Fin n) (k : ℕ) :
    List (Fin n) → List (Fin n)
  | [] => []
  | a :: rest =>
    if a = v then List.replicate (k + 1) a ++ rest
    else a :: inflateAt v k rest

private theorem inflateAt_props {n : ℕ} (R : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℕ)
    (v : Fin n) (hvR : R v v) (k : ℕ) (σ : List (Fin n)) (hv : v ∈ σ)
    (hσ : ∀ (i : ℕ) (h : i + 1 < σ.length), R (σ[i]'(by omega)) (σ[i + 1]'h)) :
    (inflateAt v k σ).length = σ.length + k ∧
    (inflateAt v k σ).head? = σ.head? ∧
    (inflateAt v k σ).getLast? = σ.getLast? ∧
    (∀ (i : ℕ) (h : i + 1 < (inflateAt v k σ).length),
      R ((inflateAt v k σ)[i]'(by omega)) ((inflateAt v k σ)[i + 1]'h)) ∧
    skelWt w (inflateAt v k σ) = skelWt w σ + k * w v v := by
  induction σ with
  | nil => simp at hv
  | cons a rest ih =>
    simp only [inflateAt]
    split_ifs with hav
    · subst hav
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp; omega
      · simp [List.replicate_succ]
      · cases rest with
        | nil => simp [List.getLast?_replicate]
        | cons b bs =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]
          simp
      · intro i hi
        simp only [List.length_append, List.length_replicate] at hi
        by_cases h1 : i + 1 < k + 1
        · have h0 : i < k + 1 := by omega
          have hl1 : (List.replicate (k + 1) a ++ rest)[i]'(by simp; omega) = a := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          have hl2 : (List.replicate (k + 1) a ++ rest)[i + 1]'(by simp; omega) = a := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          rw [hl1, hl2]; exact hvR
        · by_cases h2 : i = k
          · have hrest : 0 < rest.length := by omega
            have hl1 : (List.replicate (k + 1) a ++ rest)[i]'(by simp; omega) = a := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            have hl2 : (List.replicate (k + 1) a ++ rest)[i + 1]'(by simp; omega) =
                rest[0]'hrest := by
              rw [List.getElem_append_right (by simp; omega)]
              simp [h2]
            rw [hl1, hl2]
            simpa using hσ 0 (by simp; omega)
          · have hge : k + 1 ≤ i := by omega
            have hl1 : (List.replicate (k + 1) a ++ rest)[i]'(by simp; omega) =
                rest[i - (k + 1)]'(by omega) := by
              rw [List.getElem_append_right (by simp; omega)]; simp
            have hl2 : (List.replicate (k + 1) a ++ rest)[i + 1]'(by simp; omega) =
                rest[i - (k + 1) + 1]'(by omega) := by
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate]
              congr 1; omega
            rw [hl1, hl2]
            have hstep := hσ (i - k) (by simp; omega)
            have hidx : i - k = i - (k + 1) + 1 := by omega
            simpa [hidx] using hstep
      · clear ih
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ]
          cases hk : List.replicate (k + 1) a ++ rest with
          | nil =>
            have hlen := congrArg List.length hk
            simp at hlen
          | cons b bs =>
            have hba : b = a := by
              have h0 := congrArg List.head? hk
              simp [List.replicate_succ] at h0
              exact h0.symm
            rw [hba] at hk
            have hwt : skelWt w (a :: a :: bs) = w a a + skelWt w (a :: bs) := rfl
            rw [List.cons_append, hk, hwt, ← hk, ihk, Nat.succ_mul]
            omega
    · have hv_rest : v ∈ rest := by
        rcases List.mem_cons.mp hv with rfl | h
        · exact absurd rfl hav
        · exact h
      have hrest_ne : rest ≠ [] := List.ne_nil_of_mem hv_rest
      have hσ_rest : ∀ (i : ℕ) (h : i + 1 < rest.length),
          R (rest[i]'(by omega)) (rest[i + 1]'h) :=
        fun i h ↦ hσ (i + 1) (Nat.succ_lt_succ h)
      obtain ⟨hlen, hhd, hlt, hedg, hwt⟩ := ih hv_rest hσ_rest
      have hinf_ne : inflateAt v k rest ≠ [] := by
        intro hem; rw [hem, List.length_nil] at hlen
        have := List.length_pos_of_ne_nil hrest_ne; omega
      refine ⟨by simp [hlen]; omega, rfl, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_of_ne_nil hinf_ne, List.getLast?_cons_of_ne_nil hrest_ne, hlt]
      · intro i hi
        cases i with
        | zero =>
          have h0 : (inflateAt v k rest)[0]'(List.length_pos_of_ne_nil hinf_ne) =
              rest[0]'(List.length_pos_of_ne_nil hrest_ne) := by
            rw [← Option.some_inj,
              ← List.getElem?_eq_getElem (List.length_pos_of_ne_nil hinf_ne),
              ← List.getElem?_eq_getElem (List.length_pos_of_ne_nil hrest_ne),
              ← List.head?_eq_getElem?, ← List.head?_eq_getElem?, hhd]
          simpa [h0] using hσ 0 (by simp [List.length_pos_of_ne_nil hrest_ne])
        | succ i =>
          exact hedg i (Nat.lt_of_succ_lt_succ hi)
      · obtain ⟨b, bs, hrest_eq⟩ := List.exists_cons_of_ne_nil hrest_ne
        obtain ⟨b', bs', hinf_eq⟩ := List.exists_cons_of_ne_nil hinf_ne
        have hbb : b' = b := by
          rw [hinf_eq, hrest_eq] at hhd; exact Option.some.inj hhd
        rw [hbb] at hinf_eq
        rw [hinf_eq, skelWt, ← hinf_eq, hwt, hrest_eq, skelWt, ← hrest_eq]
        omega

/-- Finite set of all `Nodup` lists on `Fin n` (enumerated via `List.finRange` or injections). -/
private noncomputable def allSimpleSkeletons {n : ℕ} (R : Fin n → Fin n → Prop)
    (p q : Fin n) : Finset (List (Fin n)) := by
  classical
  let allLists : Finset (List (Fin n)) :=
    (Finset.range (n + 1)).biUnion fun len ↦
      (Finset.univ : Finset (Fin len → Fin n)).image List.ofFn
  exact allLists.filter (IsSimpleSkeleton R p q)

private theorem mem_allSimpleSkeletons {n : ℕ} (R : Fin n → Fin n → Prop)
    (p q : Fin n) (σ : List (Fin n)) :
    σ ∈ allSimpleSkeletons R p q ↔ IsSimpleSkeleton R p q σ := by
  classical
  simp only [allSimpleSkeletons, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact And.right
  · intro hsk
    refine ⟨⟨σ.length, ?_, fun i ↦ σ[i], List.ofFn_getElem⟩, hsk⟩
    have hle : σ.length ≤ Fintype.card (Fin n) := hsk.1.length_le_card
    simp only [Fintype.card_fin] at hle
    omega

/-- Finite set of `(skeleton, self-loop vertex)` pairs from `p` to `q`. -/
private noncomputable def allLoopPairs {n : ℕ} (R : Fin n → Fin n → Prop)
    (p q : Fin n) : Finset (List (Fin n) × Fin n) := by
  classical
  exact (allSimpleSkeletons R p q ×ˢ Finset.univ).filter fun sv ↦ sv.2 ∈ sv.1 ∧ R sv.2 sv.2

/-- Common skeleton theorem for walk-weight envelopes on an idempotent antisymmetric graph `R`. -/
private theorem skeleton_walk_bounds {n : ℕ} (R : Fin n → Fin n → Prop)
    (hidem : ∀ a b, R a b ↔ ∃ r, R a r ∧ R r b)
    (hanti : ∀ a b, R a b → R b a → a = b)
    (w : Fin n → Fin n → ℕ) (p q : Fin n) (hRpq : R p q) :
    let pairs : Finset (List (Fin n) × Fin n) := allLoopPairs R p q
    ∃ (hpairs : pairs.Nonempty),
      (∀ (j : ℕ) (π : Fin (n + j + 1) → Fin n), IsWalk R (n + j) p q π →
        pairs.inf' hpairs (fun sv ↦ w sv.2 sv.2 * j +
          (skelWt w sv.1 + (n + 1 - sv.1.length) * w sv.2 sv.2)) ≤ walkWt w π) ∧
      (∀ (j : ℕ) (π : Fin (n + j + 1) → Fin n), IsWalk R (n + j) p q π →
        walkWt w π ≤ pairs.sup' hpairs (fun sv ↦ w sv.2 sv.2 * j +
          (skelWt w sv.1 + (n + 1 - sv.1.length) * w sv.2 sv.2))) ∧
      (∀ (j : ℕ), ∀ sv ∈ pairs,
        ∃ π : Fin (n + j + 1) → Fin n, IsWalk R (n + j) p q π ∧
          walkWt w π = w sv.2 sv.2 * j +
            (skelWt w sv.1 + (n + 1 - sv.1.length) * w sv.2 sv.2)) ∧
      (∀ v : Fin n, (∃ σ, (σ, v) ∈ pairs) ↔ R p v ∧ R v v ∧ R v q) := by
  classical
  intro pairs
  have htrans : ∀ a b c, R a b → R b c → R a c := fun a b c hab hbc ↦ (hidem a c).mpr ⟨b, hab, hbc⟩
  have hwalk_to_pair : ∀ (j : ℕ) (π : Fin (n + j + 1) → Fin n), IsWalk R (n + j) p q π →
      let l := List.ofFn π
      let σ := compress l
      IsSimpleSkeleton R p q σ ∧ σ.length ≤ n ∧ (∃ v ∈ σ, R v v) ∧
      skelWt w l = walkWt w π ∧ l.length = n + j + 1 := by
    intro j π ⟨h0, hl, hsteps⟩
    let l := List.ofFn π
    have hllen : l.length = n + j + 1 := by simp [l]
    have hl_edges : ∀ (i : ℕ) (h : i + 1 < l.length),
        R (l[i]'(by omega)) (l[i + 1]'h) := by
      intro i h
      have hilt : i < n + j := by omega
      simp only [l, List.getElem_ofFn]
      exact hsteps ⟨i, hilt⟩
    have hnodup := compress_nodup_of_poset R htrans hanti l hl_edges
    have hhd : (compress l).head? = some p := by
      rw [compress_head?, List.head?_eq_getElem?]
      simp [l, h0]
    have hlast : (compress l).getLast? = some q := by
      rw [compress_getLast?, List.getLast?_eq_getElem?]
      simp only [l, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn,
        Nat.lt_succ_self, ↓reduceDIte]
      exact congrArg some hl
    have hsk : IsSimpleSkeleton R p q (compress l) :=
      ⟨hnodup, hhd, hlast, compress_adj_edges R l hl_edges⟩
    have hσ_le : (compress l).length ≤ n := by
      simpa using hnodup.length_le_card
    have hσ_lt : (compress l).length < l.length := by omega
    have hex_v : ∃ v ∈ compress l, R v v := (list_wt_decomp R w l hl_edges).2.2 hσ_lt
    have hwt_eq : skelWt w l = walkWt w π := by
      rw [skelWt_eq_sum]
      unfold walkWt
      have hsub : l.length - 1 = n + j := by omega
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun t _ ↦ ⟨⟨t.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
      intro i _
      simp only [l, List.getElem_ofFn]
      rfl
    exact ⟨hsk, hσ_le, hex_v, hwt_eq, hllen⟩
  have hwalk_exists_len : ∀ (L : ℕ), 1 ≤ L →
      ∀ (a b : Fin n), R a b → ∃ π : Fin (L + 1) → Fin n, IsWalk R L a b π := by
    intro L hL
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    clear hL
    induction m with
    | zero =>
      intro a b hab
      refine ⟨fun i ↦ if i.1 = 0 then a else b, by simp, by simp, fun t ↦ ?_⟩
      simp [hab]
    | succ m ih =>
      intro a b hab
      obtain ⟨r, har, hrb⟩ := (hidem a b).mp hab
      obtain ⟨π', hπ'0, hπ'l, hπ's⟩ := ih r b hrb
      refine ⟨Fin.cons a π', by simp, by simpa using hπ'l, fun t ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ hπ's j) t
      simpa [hπ'0] using har
  have hn_pos : 1 ≤ n := by have := p.2; omega
  obtain ⟨π₀, hπ₀⟩ := hwalk_exists_len n hn_pos p q hRpq
  have h0_info := hwalk_to_pair 0 π₀ (by simpa using hπ₀)
  obtain ⟨v₀, hv₀_mem, hv₀R⟩ := h0_info.2.2.1
  have hpairs : pairs.Nonempty := by
    refine ⟨(compress (List.ofFn π₀), v₀), ?_⟩
    simp only [pairs, allLoopPairs, Finset.mem_filter, Finset.mem_product, mem_allSimpleSkeletons,
      Finset.mem_univ, and_true]
    exact ⟨h0_info.1, hv₀_mem, hv₀R⟩
  refine ⟨hpairs, ?_, ?_, ?_, ?_⟩
  · intro j π hπ
    have hinfo := hwalk_to_pair j π hπ
    set l := List.ofFn π
    set σ := compress l
    have hllen : l.length = n + j + 1 := hinfo.2.2.2.2
    have hσ_le : σ.length ≤ n := hinfo.2.1
    have hl_edges : ∀ (i : ℕ) (h : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'h) := by
      intro i h; have hilt : i < n + j := by omega
      simp only [l, List.getElem_ofFn]
      exact hπ.2.2 ⟨i, hilt⟩
    let V : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∈ σ ∧ R v v
    have hVne : V.Nonempty := by
      obtain ⟨v, hv, hrv⟩ := hinfo.2.2.1
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hrv⟩⟩
    obtain ⟨vMin, hvMin, hvMin_eq⟩ := Finset.exists_mem_eq_inf' hVne (fun v ↦ w v v)
    have hvMin_mem : vMin ∈ σ := (Finset.mem_filter.mp hvMin).2.1
    have hvMin_R : R vMin vMin := (Finset.mem_filter.mp hvMin).2.2
    have hpair_mem : (σ, vMin) ∈ pairs := by
      simp only [pairs, allLoopPairs, Finset.mem_filter, Finset.mem_product, mem_allSimpleSkeletons,
        Finset.mem_univ, and_true]
      exact ⟨hinfo.1, hvMin_mem, hvMin_R⟩
    have hc_le : ∀ v ∈ σ, R v v → w vMin vMin ≤ w v v := by
      intro v hv hrv
      rw [← hvMin_eq]
      exact Finset.inf'_le (fun u ↦ w u u) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hrv⟩)
    have hdecomp := (list_wt_decomp R w l hl_edges).1 (w vMin vMin) hc_le
    have hsub_eq : l.length - σ.length = j + (n + 1 - σ.length) := by omega
    rw [hsub_eq, Nat.add_mul, hinfo.2.2.2.1] at hdecomp
    have hle_inf := Finset.inf'_le
      (fun sv : List (Fin n) × Fin n ↦
        w sv.2 sv.2 * j + (skelWt w sv.1 + (n + 1 - sv.1.length) * w sv.2 sv.2)) hpair_mem
    dsimp only at hle_inf
    linarith
  · intro j π hπ
    have hinfo := hwalk_to_pair j π hπ
    set l := List.ofFn π
    set σ := compress l
    have hllen : l.length = n + j + 1 := hinfo.2.2.2.2
    have hσ_le : σ.length ≤ n := hinfo.2.1
    have hl_edges : ∀ (i : ℕ) (h : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'h) := by
      intro i h; have hilt : i < n + j := by omega
      simp only [l, List.getElem_ofFn]
      exact hπ.2.2 ⟨i, hilt⟩
    let V : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∈ σ ∧ R v v
    have hVne : V.Nonempty := by
      obtain ⟨v, hv, hrv⟩ := hinfo.2.2.1
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hrv⟩⟩
    obtain ⟨vMax, hvMax, hvMax_eq⟩ := Finset.exists_mem_eq_sup' hVne (fun v ↦ w v v)
    have hvMax_mem : vMax ∈ σ := (Finset.mem_filter.mp hvMax).2.1
    have hvMax_R : R vMax vMax := (Finset.mem_filter.mp hvMax).2.2
    have hpair_mem : (σ, vMax) ∈ pairs := by
      simp only [pairs, allLoopPairs, Finset.mem_filter, Finset.mem_product, mem_allSimpleSkeletons,
        Finset.mem_univ, and_true]
      exact ⟨hinfo.1, hvMax_mem, hvMax_R⟩
    have hc_ge : ∀ v ∈ σ, R v v → w v v ≤ w vMax vMax := by
      intro v hv hrv
      rw [← hvMax_eq]
      exact Finset.le_sup' (fun u ↦ w u u) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hrv⟩)
    have hdecomp := (list_wt_decomp R w l hl_edges).2.1 (w vMax vMax) hc_ge
    have hsub_eq : l.length - σ.length = j + (n + 1 - σ.length) := by omega
    rw [hsub_eq, Nat.add_mul, hinfo.2.2.2.1] at hdecomp
    have hle_sup := Finset.le_sup'
      (fun sv : List (Fin n) × Fin n ↦
        w sv.2 sv.2 * j + (skelWt w sv.1 + (n + 1 - sv.1.length) * w sv.2 sv.2)) hpair_mem
    dsimp only at hle_sup
    linarith
  · intro j ⟨σ, v⟩ hsv
    simp only [pairs, allLoopPairs, Finset.mem_filter, Finset.mem_product, mem_allSimpleSkeletons,
      Finset.mem_univ, and_true] at hsv
    obtain ⟨⟨hnodup, hhd, hlast, hedges⟩, hv_mem, hvR⟩ := hsv
    have hσ_le : σ.length ≤ n := by simpa using hnodup.length_le_card
    set k := n + j + 1 - σ.length
    set l := inflateAt v k σ
    obtain ⟨hlen, hlhd, hllast, hledges, hlwt⟩ := inflateAt_props R w v hvR k σ hv_mem hedges
    have hllen : l.length = n + j + 1 := by dsimp only [l, k] at *; omega
    let π : Fin (n + j + 1) → Fin n := fun i ↦ l[i.1]'(by omega)
    refine ⟨π, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h0 : l.head? = some p := hlhd.trans hhd
      rw [List.head?_eq_getElem?] at h0
      have hpos : 0 < l.length := by omega
      simp only [List.getElem?_eq_getElem hpos, Option.some.injEq] at h0
      exact h0
    · have hlt : l.getLast? = some q := hllast.trans hlast
      rw [List.getLast?_eq_getElem?] at hlt
      have hidx : l.length - 1 = n + j := by omega
      have hpos : l.length - 1 < l.length := by omega
      simp only [List.getElem?_eq_getElem hpos, Option.some.injEq] at hlt
      simpa [π, hidx] using hlt
    · intro t
      exact hledges t.1 (by omega)
    · have hwt_eq : walkWt w π = skelWt w l := by
        rw [skelWt_eq_sum]
        unfold walkWt
        refine Finset.sum_bij (fun t _ ↦ ⟨t.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun t₁ _ t₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
        intro t _; rfl
      rw [hwt_eq, hlwt]
      have hk_eq : k = j + (n + 1 - σ.length) := by omega
      rw [hk_eq, Nat.add_mul]
      ring
  · intro v
    constructor
    · rintro ⟨σ, hsv⟩
      simp only [pairs, allLoopPairs, Finset.mem_filter, Finset.mem_product, mem_allSimpleSkeletons,
        Finset.mem_univ, and_true] at hsv
      obtain ⟨⟨_, hhd, hlast, hedges⟩, hv_mem, hvR⟩ := hsv
      have hreach : ∀ (i j : ℕ) (hij : i < j) (hj : j < σ.length),
          R (σ[i]'(by omega)) (σ[j]'hj) := by
        intro i j hij hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
        induction d with
        | zero => exact hedges i hj
        | succ d ih => exact htrans _ _ _ (ih (by omega) (by omega)) (hedges (i + d + 1) (by omega))
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_mem
      have hσ_pos : 0 < σ.length := by omega
      have hp0 : σ[0]'hσ_pos = p := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hσ_pos, Option.some.injEq] at hhd
        exact hhd
      have hql : σ[σ.length - 1]'(by omega) = q := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq]
          at hlast
        exact hlast
      refine ⟨?_, hvR, ?_⟩
      · by_cases h0 : idx = 0
        · have : p = v := by rw [← hp0, ← hget]; congr 1; omega
          rwa [this]
        · have h1 := hreach 0 idx (by omega) hidx
          rwa [hp0, hget] at h1
      · by_cases hl : idx = σ.length - 1
        · have : v = q := by rw [← hget, ← hql]; congr 1
          rwa [← this]
        · have h1 := hreach idx (σ.length - 1) (by omega) (by omega)
          rwa [hget, hql] at h1
    · rintro ⟨hRpv, hRvv, hRvq⟩
      let l : List (Fin n) := [p, v, q]
      have hl_edges : ∀ (i : ℕ) (h : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'h) := by
        intro i h
        have hi : i < 2 := by simp only [l, List.length_cons, List.length_nil] at h; omega
        interval_cases i
        · exact hRpv
        · exact hRvq
      refine ⟨compress l, ?_⟩
      simp only [pairs, allLoopPairs, Finset.mem_filter, Finset.mem_product, mem_allSimpleSkeletons,
        Finset.mem_univ, and_true]
      refine ⟨⟨compress_nodup_of_poset R htrans hanti l hl_edges, ?_, ?_,
        compress_adj_edges R l hl_edges⟩, compress_mem.mpr (by simp [l]), hRvv⟩
      · rw [compress_head?]; rfl
      · rw [compress_getLast?]; rfl

private theorem minTropical_sum_eq_zero_iff {ι : Type*}
    (s : Finset ι) (f : ι → MinTropical ENat) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.forall_mem_insert]
    constructor
    · intro h
      have hu := congrArg MinTropical.untrop h
      rw [MinTropical.untrop_add, MinTropical.untrop_zero, min_eq_top] at hu
      exact ⟨MinTropical.untrop_injective hu.1, ih.mp (MinTropical.untrop_injective hu.2)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, ih.mpr h2, add_zero]

private theorem minTropical_untrop_sum {ι : Type*}
    (s : Finset ι) (f : ι → MinTropical ENat) :
    (∑ i ∈ s, f i).untrop = s.inf (fun i ↦ (f i).untrop) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.inf_insert, MinTropical.untrop_add, ih]

/-- Exact walk expansion for powers of a matrix over `MinTropical ENat`. -/
private theorem minPlus_pow_eq_inf_walks {n : ℕ} (D : Matrix (Fin n) (Fin n) (MinTropical ENat))
    (L : ℕ) (hL : 1 ≤ L) (p q : Fin n) :
    let R : Fin n → Fin n → Prop := fun a b ↦ D a b ≠ 0
    let w : Fin n → Fin n → ℕ := fun a b ↦ (D a b).untrop.toNat
    let W : Finset (Fin (L + 1) → Fin n) := by classical exact Finset.univ.filter (IsWalk R L p q)
    ((D ^ L) p q ≠ 0 ↔ W.Nonempty) ∧
    ∀ (hW : W.Nonempty), ((D ^ L) p q).untrop = ((W.inf' hW (walkWt w) : ℕ) : ENat) := by
  classical
  intro R w
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  clear hL
  induction m generalizing p with
  | zero =>
    intro W
    have hiff : (D ^ 1) p q ≠ 0 ↔ W.Nonempty := by
      simp only [pow_one, W, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne
        refine ⟨fun i ↦ if i.1 = 0 then p else q, by simp, by simp, fun t ↦ ?_⟩
        simp [R, hne]
      · rintro ⟨π, h0, hl, hs⟩
        have hstep := hs ⟨0, by omega⟩
        have hc : (⟨0, by omega⟩ : Fin 1).castSucc = 0 := rfl
        have hs' : (⟨0, by omega⟩ : Fin 1).succ = Fin.last 1 := rfl
        rw [hc, hs', h0, hl] at hstep
        exact hstep
    refine ⟨hiff, fun hW ↦ ?_⟩
    have hne : D p q ≠ 0 := by simpa using hiff.mpr hW
    have hnt : (D p q).untrop ≠ ⊤ := fun h ↦ hne (MinTropical.untrop_injective h)
    have hwt : ∀ π ∈ W, walkWt w π = w p q := by
      intro π hπ
      obtain ⟨h0, hl, _⟩ := (Finset.mem_filter.mp hπ).2
      simp only [walkWt, Fin.sum_univ_one]
      have hc : (0 : Fin 1).castSucc = 0 := rfl
      have hs' : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hc, hs', h0, hl]
    have hinf : W.inf' hW (walkWt w) = w p q := by
      apply le_antisymm
      · obtain ⟨π, hπ⟩ := hW
        rw [← hwt π hπ]
        exact Finset.inf'_le (walkWt w) hπ
      · exact Finset.le_inf' hW _ fun π hπ ↦ le_of_eq (hwt π hπ).symm
    rw [pow_one, hinf]
    exact (ENat.natCast_toNat_eq_self.mpr hnt).symm
  | succ m ih =>
    intro W
    have hpow : (D ^ (m + 1 + 1)) p q = ∑ r : Fin n, D p r * (D ^ (m + 1)) r q := by
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ', Matrix.mul_apply]
    have hiff : (D ^ (m + 1 + 1)) p q ≠ 0 ↔ W.Nonempty := by
      rw [hpow]
      constructor
      · intro hne
        have hex : ∃ r : Fin n, D p r * (D ^ (m + 1)) r q ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (Finset.sum_eq_zero fun r _ ↦ hall r)
        obtain ⟨r, hr⟩ := hex
        have hpr : R p r := fun h ↦ hr (by simp [h])
        have hrq : (D ^ (m + 1)) r q ≠ 0 := fun h ↦ hr (by simp [h])
        obtain ⟨π', hπ'⟩ := (ih r).1.mp hrq
        obtain ⟨hπ'0, hπ'l, hπ's⟩ := (Finset.mem_filter.mp hπ').2
        refine ⟨Fin.cons p π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
          by simpa using hπ'l, fun t ↦ ?_⟩⟩
        refine Fin.cases ?_ (fun j ↦ hπ's j) t
        simpa [hπ'0] using hpr
      · rintro ⟨π, hπ⟩
        obtain ⟨h0, hl, hs⟩ := (Finset.mem_filter.mp hπ).2
        let r := π 1
        have hpr : D p r ≠ 0 := by
          have hstep := hs 0
          have hc : (0 : Fin (m + 1 + 1)).castSucc = 0 := rfl
          have hs' : (0 : Fin (m + 1 + 1)).succ = 1 := rfl
          rw [hc, hs', h0] at hstep
          exact hstep
        have hrq : (D ^ (m + 1)) r q ≠ 0 := by
          apply (ih r).1.mpr
          refine ⟨fun i ↦ π i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hl,
            fun j ↦ hs j.succ⟩⟩
        have hterm : D p r * (D ^ (m + 1)) r q ≠ 0 := fun h ↦ by
          rcases MinTropical.mul_eq_zero_iff.mp h with h1 | h2
          · exact hpr h1
          · exact hrq h2
        intro hsum0
        exact hterm ((minTropical_sum_eq_zero_iff _ _).mp hsum0 r (Finset.mem_univ r))
    refine ⟨hiff, fun hW ↦ ?_⟩
    rw [hpow, minTropical_untrop_sum]
    apply le_antisymm
    · obtain ⟨π, hπ, hπ_eq⟩ := Finset.exists_mem_eq_inf' hW (walkWt w)
      obtain ⟨h0, hl, hs⟩ := (Finset.mem_filter.mp hπ).2
      let r := π 1
      have hpr : D p r ≠ 0 := by
        have hstep := hs 0
        have hc : (0 : Fin (m + 1 + 1)).castSucc = 0 := rfl
        have hs' : (0 : Fin (m + 1 + 1)).succ = 1 := rfl
        rw [hc, hs', h0] at hstep; exact hstep
      have hpr_nt : (D p r).untrop ≠ ⊤ := fun h ↦ hpr (MinTropical.untrop_injective h)
      let π' : Fin (m + 1 + 1) → Fin n := fun i ↦ π i.succ
      have hπ'_mem : π' ∈ Finset.univ.filter (IsWalk R (m + 1) r q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hl, fun j ↦ hs j.succ⟩
      have hWr : (Finset.univ.filter (IsWalk R (m + 1) r q)).Nonempty := ⟨π', hπ'_mem⟩
      have hle_term :
          (Finset.univ : Finset (Fin n)).inf (fun s ↦ (D p s * (D ^ (m + 1)) s q).untrop) ≤
            (D p r * (D ^ (m + 1)) r q).untrop := Finset.inf_le (Finset.mem_univ r)
      refine le_trans hle_term ?_
      rw [MinTropical.untrop_mul, (ih r).2 hWr, ← ENat.natCast_toNat_eq_self.mpr hpr_nt,
        ← ENat.natCast_add]
      norm_cast
      rw [hπ_eq, walkWt, Fin.sum_univ_succ]
      have hc : (0 : Fin (m + 1 + 1)).castSucc = 0 := rfl
      have hs' : (0 : Fin (m + 1 + 1)).succ = 1 := rfl
      rw [hc, hs', h0]
      exact Nat.add_le_add_left (Finset.inf'_le (walkWt w) hπ'_mem) (w p r)
    · refine Finset.le_inf fun r _ ↦ ?_
      by_cases hterm0 : D p r * (D ^ (m + 1)) r q = 0
      · rw [hterm0, MinTropical.untrop_zero]; exact le_top
      · have hpr : D p r ≠ 0 := fun h ↦ hterm0 (by simp [h])
        have hrq : (D ^ (m + 1)) r q ≠ 0 := fun h ↦ hterm0 (by simp [h])
        have hpr_nt : (D p r).untrop ≠ ⊤ := fun h ↦ hpr (MinTropical.untrop_injective h)
        have hWr : (Finset.univ.filter (IsWalk R (m + 1) r q)).Nonempty := (ih r).1.mp hrq
        obtain ⟨π', hπ'_mem, hπ'_eq⟩ := Finset.exists_mem_eq_inf' hWr (walkWt w)
        obtain ⟨hπ'0, hπ'l, hπ's⟩ := (Finset.mem_filter.mp hπ'_mem).2
        let π : Fin (m + 1 + 1 + 1) → Fin n := Fin.cons p π'
        have hπ_mem : π ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π], by simpa [π] using hπ'l,
            fun t ↦ ?_⟩
          refine Fin.cases ?_ (fun j ↦ hπ's j) t
          simpa [π, hπ'0] using hpr
        rw [MinTropical.untrop_mul, (ih r).2 hWr, ← ENat.natCast_toNat_eq_self.mpr hpr_nt,
          ← ENat.natCast_add]
        norm_cast
        have hle := Finset.inf'_le (walkWt w) hπ_mem
        refine le_trans hle ?_
        rw [walkWt, Fin.sum_univ_succ, hπ'_eq]
        have hstep0 : w (π (0 : Fin (m + 1 + 1)).castSucc) (π (0 : Fin (m + 1 + 1)).succ) =
            w p r := by simp [π, hπ'0]
        rw [hstep0]
        exact le_rfl

/-- Exact walk expansion for powers of a matrix over `MaxPlusNat`. -/
private theorem maxPlus_pow_eq_sup_walks {n : ℕ} (D : Matrix (Fin n) (Fin n) MaxPlusNat)
    (L : ℕ) (hL : 1 ≤ L) (p q : Fin n) :
    let R : Fin n → Fin n → Prop := fun a b ↦ D a b ≠ 0
    let w : Fin n → Fin n → ℕ := fun a b ↦ match (D a b).untrop with | ⊥ => 0 | (m : ℕ) => m
    let W : Finset (Fin (L + 1) → Fin n) := by classical exact Finset.univ.filter (IsWalk R L p q)
    ((D ^ L) p q ≠ 0 ↔ W.Nonempty) ∧
    ∀ (hW : W.Nonempty), ((D ^ L) p q).untrop = ((W.sup' hW (walkWt w) : ℕ) : WithBot ℕ) := by
  classical
  intro R w
  have hcoe_of_ne : ∀ x : MaxPlusNat, x ≠ 0 →
      x.untrop = ((match x.untrop with | ⊥ => 0 | (m : ℕ) => m : ℕ) : WithBot ℕ) := by
    intro x hx
    cases h : x.untrop with
    | bot => exact absurd (MaxPlusNat.untrop_injective (h.trans MaxPlusNat.untrop_zero.symm)) hx
    | coe m => rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  clear hL
  induction m generalizing p with
  | zero =>
    intro W
    have hiff : (D ^ 1) p q ≠ 0 ↔ W.Nonempty := by
      simp only [pow_one, W, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne
        refine ⟨fun i ↦ if i.1 = 0 then p else q, by simp, by simp, fun t ↦ ?_⟩
        simp [R, hne]
      · rintro ⟨π, h0, hl, hs⟩
        have hstep := hs ⟨0, by omega⟩
        have hc : (⟨0, by omega⟩ : Fin 1).castSucc = 0 := rfl
        have hs' : (⟨0, by omega⟩ : Fin 1).succ = Fin.last 1 := rfl
        rw [hc, hs', h0, hl] at hstep
        exact hstep
    refine ⟨hiff, fun hW ↦ ?_⟩
    have hne : D p q ≠ 0 := by simpa using hiff.mpr hW
    have hwt : ∀ π ∈ W, walkWt w π = w p q := by
      intro π hπ
      obtain ⟨h0, hl, _⟩ := (Finset.mem_filter.mp hπ).2
      simp only [walkWt, Fin.sum_univ_one]
      have hc : (0 : Fin 1).castSucc = 0 := rfl
      have hs' : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hc, hs', h0, hl]
    have hsup : W.sup' hW (walkWt w) = w p q := by
      apply le_antisymm
      · exact Finset.sup'_le hW _ fun π hπ ↦ le_of_eq (hwt π hπ)
      · obtain ⟨π, hπ⟩ := hW
        rw [← hwt π hπ]
        exact Finset.le_sup' (walkWt w) hπ
    rw [pow_one, hsup]
    exact hcoe_of_ne (D p q) hne
  | succ m ih =>
    intro W
    have hpow : (D ^ (m + 1 + 1)) p q = ∑ r : Fin n, D p r * (D ^ (m + 1)) r q := by
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ', Matrix.mul_apply]
    have hiff : (D ^ (m + 1 + 1)) p q ≠ 0 ↔ W.Nonempty := by
      rw [hpow]
      constructor
      · intro hne
        have hex : ∃ r : Fin n, D p r * (D ^ (m + 1)) r q ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (Finset.sum_eq_zero fun r _ ↦ hall r)
        obtain ⟨r, hr⟩ := hex
        have hpr : R p r := fun h ↦ hr (by simp [h])
        have hrq : (D ^ (m + 1)) r q ≠ 0 := fun h ↦ hr (by simp [h])
        obtain ⟨π', hπ'⟩ := (ih r).1.mp hrq
        obtain ⟨hπ'0, hπ'l, hπ's⟩ := (Finset.mem_filter.mp hπ').2
        refine ⟨Fin.cons p π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
          by simpa using hπ'l, fun t ↦ ?_⟩⟩
        refine Fin.cases ?_ (fun j ↦ hπ's j) t
        simpa [hπ'0] using hpr
      · rintro ⟨π, hπ⟩
        obtain ⟨h0, hl, hs⟩ := (Finset.mem_filter.mp hπ).2
        let r := π 1
        have hpr : D p r ≠ 0 := by
          have hstep := hs 0
          have hc : (0 : Fin (m + 1 + 1)).castSucc = 0 := rfl
          have hs' : (0 : Fin (m + 1 + 1)).succ = 1 := rfl
          rw [hc, hs', h0] at hstep; exact hstep
        have hrq : (D ^ (m + 1)) r q ≠ 0 := by
          apply (ih r).1.mpr
          refine ⟨fun i ↦ π i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hl,
            fun j ↦ hs j.succ⟩⟩
        have hterm : D p r * (D ^ (m + 1)) r q ≠ 0 := mul_ne_zero hpr hrq
        intro hsum0
        exact hterm (MaxPlusNat.sum_eq_zero_iff.mp hsum0 r (Finset.mem_univ r))
    refine ⟨hiff, fun hW ↦ ?_⟩
    rw [hpow, MaxPlusNat.untrop_sum]
    apply le_antisymm
    · refine Finset.sup_le fun r _ ↦ ?_
      by_cases hterm0 : D p r * (D ^ (m + 1)) r q = 0
      · rw [hterm0, MaxPlusNat.untrop_zero]; exact bot_le
      · have hpr : D p r ≠ 0 := fun h ↦ hterm0 (by simp [h])
        have hrq : (D ^ (m + 1)) r q ≠ 0 := fun h ↦ hterm0 (by simp [h])
        have hWr : (Finset.univ.filter (IsWalk R (m + 1) r q)).Nonempty := (ih r).1.mp hrq
        obtain ⟨π', hπ'_mem, hπ'_eq⟩ := Finset.exists_mem_eq_sup' hWr (walkWt w)
        obtain ⟨hπ'0, hπ'l, hπ's⟩ := (Finset.mem_filter.mp hπ'_mem).2
        let π : Fin (m + 1 + 1 + 1) → Fin n := Fin.cons p π'
        have hπ_mem : π ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π], by simpa [π] using hπ'l,
            fun t ↦ ?_⟩
          refine Fin.cases ?_ (fun j ↦ hπ's j) t
          simpa [π, hπ'0] using hpr
        rw [MaxPlusNat.untrop_mul, (ih r).2 hWr, hcoe_of_ne (D p r) hpr]
        norm_cast
        have hle := Finset.le_sup' (walkWt w) hπ_mem
        refine le_trans ?_ hle
        rw [walkWt, Fin.sum_univ_succ, hπ'_eq]
        have hstep0 : w (π (0 : Fin (m + 1 + 1)).castSucc) (π (0 : Fin (m + 1 + 1)).succ) =
            w p r := by simp [π, hπ'0]
        rw [hstep0]
        exact le_rfl
    · obtain ⟨π, hπ, hπ_eq⟩ := Finset.exists_mem_eq_sup' hW (walkWt w)
      obtain ⟨h0, hl, hs⟩ := (Finset.mem_filter.mp hπ).2
      let r := π 1
      have hpr : D p r ≠ 0 := by
        have hstep := hs 0
        have hc : (0 : Fin (m + 1 + 1)).castSucc = 0 := rfl
        have hs' : (0 : Fin (m + 1 + 1)).succ = 1 := rfl
        rw [hc, hs', h0] at hstep; exact hstep
      let π' : Fin (m + 1 + 1) → Fin n := fun i ↦ π i.succ
      have hπ'_mem : π' ∈ Finset.univ.filter (IsWalk R (m + 1) r q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hl, fun j ↦ hs j.succ⟩
      have hWr : (Finset.univ.filter (IsWalk R (m + 1) r q)).Nonempty := ⟨π', hπ'_mem⟩
      have hle_term : (D p r * (D ^ (m + 1)) r q).untrop ≤
          (Finset.univ : Finset (Fin n)).sup (fun s ↦ (D p s * (D ^ (m + 1)) s q).untrop) :=
        Finset.le_sup (f := fun s ↦ (D p s * (D ^ (m + 1)) s q).untrop) (Finset.mem_univ r)
      refine le_trans ?_ hle_term
      rw [MaxPlusNat.untrop_mul, (ih r).2 hWr, hcoe_of_ne (D p r) hpr]
      norm_cast
      rw [hπ_eq, walkWt, Fin.sum_univ_succ]
      have hc : (0 : Fin (m + 1 + 1)).castSucc = 0 := rfl
      have hs' : (0 : Fin (m + 1 + 1)).succ = 1 := rfl
      rw [hc, hs', h0]
      exact Nat.add_le_add_left (Finset.le_sup' (walkWt w) hπ'_mem) (w p r)

/-- Finite-entry strengthened **Lemma 5.2 (`lemma:polymatrix`)** over `ℕ_{min,+}`:
for any trim PA-WA `A`, `𝔹`-idempotent word matrix `D = A.wordMatrix y`, and states `p, q` with
`D p q ≠ 0`, there exist `b ≥ 1`, `c, d : ℕ` such that `((D ^ (b + i)) p q).untrop = ↑(c * i + d)`
for all `i ≥ 0`, and `c` is the minimum of `(D r r).untrop.toNat` over all self-loop states `r`
with `D p r ≠ 0 ∧ D r r ≠ 0 ∧ D r q ≠ 0`. -/
theorem polymatrix_minPlus_fin {n : ℕ}
    (A : WeightedAutomaton (Fin n) α (MinTropical ENat))
    (hTrim : A.IsTrim) (hPA : A.IsPolynomiallyAmbiguous)
    {y : List α} (hIdem : IsIdempotentMinPlus (A.wordMatrix y))
    {p q : Fin n} (hpq : A.wordMatrix y p q ≠ 0) :
    let D := A.wordMatrix y
    ∃ (b c d : ℕ), 1 ≤ b ∧
      (∀ i : ℕ, ((D ^ (b + i)) p q).untrop = ((c * i + d : ℕ) : ENat)) ∧
      (∀ r : Fin n, D p r ≠ 0 → D r r ≠ 0 → D r q ≠ 0 → c ≤ (D r r).untrop.toNat) ∧
      (∃ r : Fin n, D p r ≠ 0 ∧ D r r ≠ 0 ∧ D r q ≠ 0 ∧ c = (D r r).untrop.toNat) := by
  classical
  intro D
  let R : Fin n → Fin n → Prop := fun a b ↦ D a b ≠ 0
  let w : Fin n → Fin n → ℕ := fun a b ↦ (D a b).untrop.toNat
  have hidemR : ∀ a b, R a b ↔ ∃ r, R a r ∧ R r b := by
    intro a b
    have hD2 : minPlusToBool.mapMatrix (D * D) = minPlusToBool.mapMatrix D := by
      rw [map_mul]; exact (isIdempotentMinPlus_iff D).mp hIdem
    have hentry := congrFun (congrFun hD2 a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hentry
    rw [show R a b ↔ minPlusToBool (D a b) = 1 from (minPlusToBool_eq_one_iff _).symm, ← hentry,
      Matrix.mul_apply, map_sum, BoolSR.sum_eq_one_iff]
    refine exists_congr fun r ↦ ?_
    simp only [Finset.mem_univ, true_and, map_mul, BoolSR.eq_one_iff_ne_zero, ne_eq,
      BoolSR.mul_eq_zero_iff, not_or, minPlusToBool_eq_zero_iff, R]
  have hantiR : ∀ a b, R a b → R b a → a = b := by
    intro a b hab hba
    have haa : R a a := (hidemR a a).mpr ⟨b, hab, hba⟩
    have hbb : R b b := (hidemR b b).mpr ⟨a, hba, hab⟩
    have hpath : ∀ u v, R u v → A.HasPath y u v := fun u v huv ↦ by
      rw [← minPlusToBool_wordMatrix_eq_one_iff]
      exact (minPlusToBool_eq_one_iff _).mpr huv
    exact no_nontrivial_cycle_of_polyAmbiguous A hTrim hPA
      (hpath a b hab) (hpath b a hba) (hpath a a haa) (hpath b b hbb)
  obtain ⟨hpairs, hlo, _, hach, hloop⟩ := skeleton_walk_bounds R hidemR hantiR w p q hpq
  let pairs := allLoopPairs R p q
  let cfn : List (Fin n) × Fin n → ℕ := fun sv ↦ w sv.2 sv.2
  let dfn : List (Fin n) × Fin n → ℕ := fun sv ↦ skelWt w sv.1 + (n + 1 - sv.1.length) * w sv.2 sv.2
  obtain ⟨hsMin, haff⟩ := exists_min_affine_eventually_eq pairs hpairs cfn dfn
  let cstar := pairs.inf' hpairs cfn
  let sMin := pairs.filter (fun x ↦ cfn x = cstar)
  let dstar := sMin.inf' hsMin dfn
  have hn_pos : 1 ≤ n := by have := p.2; omega
  refine ⟨n + dstar, cstar, cstar * dstar + dstar, by omega, ?_, ?_, ?_⟩
  · intro i
    have hlen : 1 ≤ n + (dstar + i) := by omega
    have hadd : n + dstar + i = n + (dstar + i) := by omega
    rw [hadd]
    have hpow := minPlus_pow_eq_inf_walks D (n + (dstar + i)) hlen p q
    have ⟨sv₀, hsv₀⟩ := hpairs
    obtain ⟨π₀, hπ₀, _⟩ := hach (dstar + i) sv₀ hsv₀
    have hW : (Finset.univ.filter (IsWalk R (n + (dstar + i)) p q)).Nonempty :=
      ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₀⟩⟩
    rw [hpow.2 hW]
    congr 1
    have hEq_inf : (Finset.univ.filter (IsWalk R (n + (dstar + i)) p q)).inf' hW (walkWt w) =
        pairs.inf' hpairs (fun sv ↦ cfn sv * (dstar + i) + dfn sv) := by
      apply le_antisymm
      · refine Finset.le_inf' hpairs _ fun sv hsv ↦ ?_
        obtain ⟨π, hπ, hπw⟩ := hach (dstar + i) sv hsv
        rw [← hπw]
        exact Finset.inf'_le (walkWt w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩)
      · refine Finset.le_inf' hW _ fun π hπ ↦ hlo (dstar + i) π (Finset.mem_filter.mp hπ).2
    rw [hEq_inf, haff (dstar + i) (Nat.le_add_right dstar i)]
    ring
  · intro r hpr hrr hrq
    obtain ⟨σ, hσr⟩ := (hloop r).mpr ⟨hpr, hrr, hrq⟩
    exact Finset.inf'_le cfn hσr
  · obtain ⟨⟨σ, r⟩, hmem, hceq⟩ := Finset.exists_mem_eq_inf' hpairs cfn
    obtain ⟨hpr, hrr, hrq⟩ := (hloop r).mp ⟨σ, hmem⟩
    exact ⟨r, hpr, hrr, hrq, hceq⟩

/-- **Lemma 5.2 (`lemma:polymatrix`)** over `ℕ_{min,+}`: for a trim polynomially-ambiguous WA
over `ℕ_{min,+}` and every `𝔹`-idempotent word matrix `D = A.wordMatrix y` and states `p, q`,
there exist `c, d ∈ ℕ ∪ {+∞}` and `b ≥ 1` such that `((D ^ (b + i)) p q).untrop = c * i + d`
for all `i ≥ 0`. -/
theorem polymatrix_minPlus {n : ℕ}
    (A : WeightedAutomaton (Fin n) α (MinTropical ENat))
    (hTrim : A.IsTrim) (hPA : A.IsPolynomiallyAmbiguous)
    {y : List α} (hIdem : IsIdempotentMinPlus (A.wordMatrix y))
    (p q : Fin n) :
    ∃ (c d : ENat) (b : ℕ), 1 ≤ b ∧
      ∀ i : ℕ, ((A.wordMatrix y ^ (b + i)) p q).untrop = c * (i : ENat) + d := by
  classical
  by_cases hpq : A.wordMatrix y p q = 0
  · refine ⟨⊤, ⊤, 1, le_rfl, fun i ↦ ?_⟩
    have hpow_idem : minPlusToBool.mapMatrix (A.wordMatrix y ^ (1 + i)) =
        minPlusToBool.mapMatrix (A.wordMatrix y) := by
      rw [map_pow]
      exact IsIdempotentElem.pow_eq ((isIdempotentMinPlus_iff _).mp hIdem) (by omega)
    have h0 : (A.wordMatrix y ^ (1 + i)) p q = 0 := by
      rw [← minPlusToBool_eq_zero_iff]
      have hent := congrFun (congrFun hpow_idem p) q
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hent
      rw [hent, hpq, map_zero]
    rw [h0, MinTropical.untrop_zero, add_top]
  · obtain ⟨b, c, d, hb, haff, _, _⟩ := polymatrix_minPlus_fin A hTrim hPA hIdem hpq
    refine ⟨(c : ENat), (d : ENat), b, hb, fun i ↦ ?_⟩
    rw [haff i]
    push_cast
    rfl

/-- Finite-entry strengthened **Lemma 5.2 (`lemma:polymatrix`)** over `ℕ_{max,+}`:
for any trim PA-WA `A`, `𝔹`-idempotent word matrix `D = A.wordMatrix y`, and states `p, q` with
`D p q ≠ 0`, there exist `b ≥ 1`, `c, d : ℕ` such that `((D ^ (b + i)) p q).untrop = ↑(c * i + d)`
for all `i ≥ 0`, and `c` is the maximum of the weight of `D r r` over all self-loop states `r`
with `D p r ≠ 0 ∧ D r r ≠ 0 ∧ D r q ≠ 0`. -/
theorem polymatrix_maxPlus_fin {n : ℕ}
    (A : WeightedAutomaton (Fin n) α MaxPlusNat)
    (hTrim : A.IsTrim) (hPA : A.IsPolynomiallyAmbiguous)
    {y : List α} (hIdem : IsIdempotentMaxPlus (A.wordMatrix y))
    {p q : Fin n} (hpq : A.wordMatrix y p q ≠ 0) :
    let D := A.wordMatrix y
    let wt : MaxPlusNat → ℕ := fun x ↦ match x.untrop with | ⊥ => 0 | (m : ℕ) => m
    ∃ (b c d : ℕ), 1 ≤ b ∧
      (∀ i : ℕ, ((D ^ (b + i)) p q).untrop = ((c * i + d : ℕ) : WithBot ℕ)) ∧
      (∀ r : Fin n, D p r ≠ 0 → D r r ≠ 0 → D r q ≠ 0 → wt (D r r) ≤ c) ∧
      (∃ r : Fin n, D p r ≠ 0 ∧ D r r ≠ 0 ∧ D r q ≠ 0 ∧ c = wt (D r r)) := by
  classical
  intro D wt
  let R : Fin n → Fin n → Prop := fun a b ↦ D a b ≠ 0
  let w : Fin n → Fin n → ℕ := fun a b ↦ wt (D a b)
  have hidemR : ∀ a b, R a b ↔ ∃ r, R a r ∧ R r b := by
    intro a b
    have hD2 : maxPlusToBool.mapMatrix (D * D) = maxPlusToBool.mapMatrix D := by
      rw [map_mul]; exact (isIdempotentMaxPlus_iff D).mp hIdem
    have hentry := congrFun (congrFun hD2 a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hentry
    rw [show R a b ↔ maxPlusToBool (D a b) = 1 from (maxPlusToBool_eq_one_iff _).symm, ← hentry,
      Matrix.mul_apply, map_sum, BoolSR.sum_eq_one_iff]
    refine exists_congr fun r ↦ ?_
    simp only [Finset.mem_univ, true_and, map_mul, BoolSR.eq_one_iff_ne_zero, ne_eq,
      BoolSR.mul_eq_zero_iff, not_or, maxPlusToBool_eq_zero_iff, R]
  have hantiR : ∀ a b, R a b → R b a → a = b := by
    intro a b hab hba
    have haa : R a a := (hidemR a a).mpr ⟨b, hab, hba⟩
    have hbb : R b b := (hidemR b b).mpr ⟨a, hba, hab⟩
    have hpath : ∀ u v, R u v → A.HasPath y u v := fun u v huv ↦ by
      rw [← maxPlusToBool_wordMatrix_eq_one_iff]
      exact (maxPlusToBool_eq_one_iff _).mpr huv
    exact no_nontrivial_cycle_of_polyAmbiguous A hTrim hPA
      (hpath a b hab) (hpath b a hba) (hpath a a haa) (hpath b b hbb)
  obtain ⟨hpairs, _, hhi, hach, hloop⟩ := skeleton_walk_bounds R hidemR hantiR w p q hpq
  let pairs := allLoopPairs R p q
  let cfn : List (Fin n) × Fin n → ℕ := fun sv ↦ w sv.2 sv.2
  let dfn : List (Fin n) × Fin n → ℕ := fun sv ↦ skelWt w sv.1 + (n + 1 - sv.1.length) * w sv.2 sv.2
  obtain ⟨hsMax, haff⟩ := exists_max_affine_eventually_eq pairs hpairs cfn dfn
  let cstar := pairs.sup' hpairs cfn
  let sMax := pairs.filter (fun x ↦ cfn x = cstar)
  let dstar := sMax.sup' hsMax dfn
  let M := pairs.sup' hpairs dfn
  have hn_pos : 1 ≤ n := by have := p.2; omega
  refine ⟨n + M, cstar, cstar * M + dstar, by omega, ?_, ?_, ?_⟩
  · intro i
    have hlen : 1 ≤ n + (M + i) := by omega
    have hadd : n + M + i = n + (M + i) := by omega
    rw [hadd]
    have hpow := maxPlus_pow_eq_sup_walks D (n + (M + i)) hlen p q
    have ⟨sv₀, hsv₀⟩ := hpairs
    obtain ⟨π₀, hπ₀, _⟩ := hach (M + i) sv₀ hsv₀
    have hW : (Finset.univ.filter (IsWalk R (n + (M + i)) p q)).Nonempty :=
      ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₀⟩⟩
    rw [hpow.2 hW]
    congr 1
    have hEq_sup : (Finset.univ.filter (IsWalk R (n + (M + i)) p q)).sup' hW (walkWt w) =
        pairs.sup' hpairs (fun sv ↦ cfn sv * (M + i) + dfn sv) := by
      apply le_antisymm
      · refine Finset.sup'_le hW _ fun π hπ ↦ hhi (M + i) π (Finset.mem_filter.mp hπ).2
      · refine Finset.sup'_le hpairs _ fun sv hsv ↦ ?_
        obtain ⟨π, hπ, hπw⟩ := hach (M + i) sv hsv
        rw [← hπw]
        exact Finset.le_sup' (walkWt w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩)
    change (Finset.univ.filter (IsWalk R (n + (M + i)) p q)).sup' hW (walkWt w) = _
    rw [hEq_sup, haff (M + i) (Nat.le_add_right M i)]
    ring
  · intro r hpr hrr hrq
    obtain ⟨σ, hσr⟩ := (hloop r).mpr ⟨hpr, hrr, hrq⟩
    exact Finset.le_sup' cfn hσr
  · obtain ⟨⟨σ, r⟩, hmem, hceq⟩ := Finset.exists_mem_eq_sup' hpairs cfn
    obtain ⟨hpr, hrr, hrq⟩ := (hloop r).mp ⟨σ, hmem⟩
    exact ⟨r, hpr, hrr, hrq, hceq⟩

/-- **Section 6 (`lemma:polymatrix` over `ℕ_{max,+}`)**: for a trim polynomially-ambiguous WA
over `ℕ_{max,+}` and every `𝔹`-idempotent word matrix `D = A.wordMatrix y` and states `p, q`,
there exist `c, d ∈ ℕ_{max,+}` and `b ≥ 1` such that `(D ^ (b + i)) p q = c ^ i * d`
for all `i ≥ 0`. -/
theorem polymatrix_maxPlus {n : ℕ}
    (A : WeightedAutomaton (Fin n) α MaxPlusNat)
    (hTrim : A.IsTrim) (hPA : A.IsPolynomiallyAmbiguous)
    {y : List α} (hIdem : IsIdempotentMaxPlus (A.wordMatrix y))
    (p q : Fin n) :
    ∃ (c d : MaxPlusNat) (b : ℕ), 1 ≤ b ∧
      ∀ i : ℕ, (A.wordMatrix y ^ (b + i)) p q = c ^ i * d := by
  by_cases hpq : A.wordMatrix y p q = 0
  · refine ⟨0, 0, 1, le_rfl, fun i ↦ ?_⟩
    have hpow_idem : maxPlusToBool.mapMatrix (A.wordMatrix y ^ (1 + i)) =
        maxPlusToBool.mapMatrix (A.wordMatrix y) := by
      rw [map_pow]
      exact IsIdempotentElem.pow_eq ((isIdempotentMaxPlus_iff _).mp hIdem) (by omega)
    have h0 : (A.wordMatrix y ^ (1 + i)) p q = 0 := by
      rw [← maxPlusToBool_eq_zero_iff]
      have hent := congrFun (congrFun hpow_idem p) q
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hent
      rw [hent, hpq, map_zero]
    rw [h0, mul_zero]
  · obtain ⟨b, c, d, hb, haff, _, _⟩ := polymatrix_maxPlus_fin A hTrim hPA hIdem hpq
    refine ⟨MaxPlusNat.ofNatVal c, MaxPlusNat.ofNatVal d, b, hb, fun i ↦ ?_⟩
    apply MaxPlusNat.untrop_injective
    rw [haff i, MaxPlusNat.untrop_mul, MaxPlusNat.untrop_pow,
      MaxPlusNat.untrop_ofNatVal, MaxPlusNat.untrop_ofNatVal]
    have hnsmul : i • (c : WithBot ℕ) = ((i * c : ℕ) : WithBot ℕ) := by
      induction i with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, ih]
        change ((k * c + c : ℕ) : WithBot ℕ) = (( (k + 1) * c : ℕ) : WithBot ℕ)
        congr 1; ring
    rw [hnsmul]
    change ((c * i + d : ℕ) : WithBot ℕ) = ((i * c + d : ℕ) : WithBot ℕ)
    congr 1; ring

end PolyMatrix

end Papers.arxiv_2001_06272
