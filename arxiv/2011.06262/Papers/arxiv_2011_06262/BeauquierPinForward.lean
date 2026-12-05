module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Reducing the time
   complexity of testing for local threshold testability", arXiv:2011.06262,
   https://arxiv.org/abs/2011.06262. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06262.Defs

/-!
# Forward Direction of the Beauquier–Pin Theorem (Theorem 1)

Proves the forward direction of Theorem 1 of A. N. Trahtman (`arXiv:2011.06262`, citing
Beauquier–Pin 1989): if a language `L` is locally threshold testable, then its syntactic semigroup
`SyntacticSemigroup L` is aperiodic and satisfies the identity `e a f u e b f = e b f u e a f`
for all idempotents `e, f` and elements `a, u, b`. Over a finite alphabet, `L` is also regular.

## Main results

* `thresholdEquiv_append_left`, `thresholdEquiv_append_right`
* `factorOccurrences_append_overlap`
* `isAperiodic_syntacticSemigroup_of_ltt`
* `satisfiesBPIdentity_syntacticSemigroup_of_ltt`
* `isRegular_of_ltt`
-/

public section

namespace Papers.arxiv_2011_06262

section FactorArithmetic

variable {α : Type*}

/-- Prefix of `x ++ y` depends only on `x` and `prefixWord m y`. -/
theorem prefixWord_append_eq_of_prefixWord_eq {m : ℕ} {x u v : List α}
    (h : prefixWord m u = prefixWord m v) :
    prefixWord m (x ++ u) = prefixWord m (x ++ v) := by
  simp only [prefixWord_eq_take, List.take_append] at h ⊢
  congr 1
  have hle : m - x.length ≤ m := Nat.sub_le m x.length
  calc
    u.take (m - x.length) = (u.take m).take (m - x.length) := by
      rw [List.take_take, Nat.min_eq_left hle]
    _ = (v.take m).take (m - x.length) := by rw [h]
    _ = v.take (m - x.length) := by rw [List.take_take, Nat.min_eq_left hle]

/-- Suffix of `x ++ y` depends only on `x`, `suffixWord m y`, and `min y.length m`. -/
theorem suffixWord_append_left_eq {m : ℕ} {x u v : List α}
    (hs : suffixWord m u = suffixWord m v) :
    suffixWord m (x ++ u) = suffixWord m (x ++ v) := by
  have hlen : (suffixWord m u).length = (suffixWord m v).length := congrArg List.length hs
  simp only [suffixWord_eq_drop, List.length_drop] at hs hlen
  by_cases hmu : u.length < m
  · have hmv : v.length < m := by omega
    have huv : u = v := by
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hmu), Nat.sub_eq_zero_of_le (Nat.le_of_lt hmv),
        List.drop_zero, List.drop_zero] at hs
      exact hs
    rw [huv]
  · have hmv : m ≤ v.length := by omega
    simp only [suffixWord_eq_drop, List.length_append, List.drop_append]
    have hx1 : x.drop (x.length + u.length - m) = [] := List.drop_eq_nil_of_le (by omega)
    have hx2 : x.drop (x.length + v.length - m) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hx1, hx2, List.nil_append, List.nil_append]
    have h1 : x.length + u.length - m - x.length = u.length - m := by omega
    have h2 : x.length + v.length - m - x.length = v.length - m := by omega
    rw [h1, h2, hs]

/-- Prefix of `u ++ y` depends only on `prefixWord m u` and `y`. -/
theorem prefixWord_append_right_eq {m : ℕ} {u v y : List α}
    (hp : prefixWord m u = prefixWord m v) :
    prefixWord m (u ++ y) = prefixWord m (v ++ y) := by
  have hlen : (prefixWord m u).length = (prefixWord m v).length := congrArg List.length hp
  simp only [prefixWord_eq_take, List.length_take] at hp hlen
  simp only [prefixWord_eq_take, List.take_append]
  rw [hp]
  have hsub : m - u.length = m - v.length := by omega
  rw [hsub]

/-- Suffix of `u ++ y` depends only on `suffixWord m u` and `y`. -/
theorem suffixWord_append_right_eq {m : ℕ} {u v y : List α}
    (hs : suffixWord m u = suffixWord m v) :
    suffixWord m (u ++ y) = suffixWord m (v ++ y) := by
  have hlen : (suffixWord m u).length = (suffixWord m v).length := congrArg List.length hs
  simp only [suffixWord_eq_drop, List.length_drop] at hs hlen
  simp only [suffixWord_eq_drop, List.length_append, List.drop_append]
  have h1 : u.drop (u.length + y.length - m) =
      (u.drop (u.length - m)).drop (u.length + y.length - m - (u.length - m)) := by
    rw [List.drop_drop]
    congr 1
    omega
  have h2 : v.drop (v.length + y.length - m) =
      (v.drop (v.length - m)).drop (v.length + y.length - m - (v.length - m)) := by
    rw [List.drop_drop]
    congr 1
    omega
  have h3 : u.length + y.length - m - (u.length - m) =
      v.length + y.length - m - (v.length - m) := by omega
  have h4 : u.length + y.length - m - u.length = v.length + y.length - m - v.length := by omega
  rw [h1, h2, h3, h4, hs]

/-- Length-`k` occurrences in `x ++ y` decompose into occurrences wholly in `x`,
occurrences straddling the boundary (counted via `suffixWord (k - 1) x ++ prefixWord (k - 1) y`),
and occurrences wholly in `y`. -/
theorem factorOccurrences_append_decomp {k : ℕ} (hk : 0 < k) (f x y : List α) (hf : f.length = k) :
    factorOccurrences f (x ++ y) =
      factorOccurrences f x +
      factorOccurrences f (suffixWord (k - 1) x ++ prefixWord (k - 1) y) +
      factorOccurrences f y := by
  simp only [factorOccurrences_eq_ncard]
  set sx := suffixWord (k - 1) x
  set py := prefixWord (k - 1) y
  let A : Set ℕ := factorOccSet f x
  let B : Set ℕ := { i | i + k ≤ (x ++ y).length ∧ x.length < i + k ∧ i < x.length ∧
    ((x ++ y).drop i).take k = f }
  let C : Set ℕ := (· + x.length) '' factorOccSet f y
  have hpart : factorOccSet f (x ++ y) = A ∪ B ∪ C := by
    ext i
    simp only [A, B, C, Set.mem_union, Set.mem_image, mem_factorOccSet_iff, hf,
      Set.mem_ofPred_eq, List.length_append]
    constructor
    · rintro ⟨hi, htake⟩
      by_cases h1 : i + k ≤ x.length
      · left; left
        refine ⟨h1, ?_⟩
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp; omega)] at htake
        exact htake
      · by_cases h2 : i < x.length
        · left; right
          exact ⟨hi, by omega, h2, htake⟩
        · right
          refine ⟨i - x.length, ⟨by omega, ?_⟩, by omega⟩
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at htake
          exact htake
    · rintro ((⟨h1, htake⟩ | ⟨h1, _, _, htake⟩) | ⟨j, ⟨hj, htake⟩, rfl⟩)
      · refine ⟨by omega, ?_⟩
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp; omega)]
        exact htake
      · exact ⟨h1, htake⟩
      · refine ⟨by omega, ?_⟩
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          Nat.add_sub_cancel]
        exact htake
  have hfinA : A.Finite := factorOccSet_finite f x
  have hfinC : C.Finite := (factorOccSet_finite f y).image _
  have hfinB : B.Finite := (factorOccSet_finite f (x ++ y)).subset fun i hi => by
    rw [mem_factorOccSet_iff, hf]
    exact ⟨hi.1, hi.2.2.2⟩
  have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun i hA hB => by
    have h1 : i + k ≤ x.length := hf ▸ (mem_factorOccSet_iff.mp hA).1
    have h2 : x.length < i + k := hB.2.1
    omega
  have hdisjABC : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun i hAB hC => by
    rcases hC with ⟨j, _, rfl⟩
    rcases hAB with hA | hB
    · have : j + x.length + k ≤ x.length := hf ▸ (mem_factorOccSet_iff.mp hA).1
      omega
    · have : j + x.length < x.length := hB.2.2.1
      omega
  rw [hpart, Set.ncard_union_eq hdisjABC (hfinA.union hfinB) hfinC,
    Set.ncard_union_eq hdisjAB hfinA hfinB,
    Set.ncard_image_of_injective _ (add_left_injective x.length)]
  congr 1
  congr 1
  -- Show `B` is in bijection with `factorOccSet f (sx ++ py)` via `i ↦ i - (x.length - (k - 1))`
  set d := x.length - (k - 1)
  have hB_eq : B = (· + d) '' factorOccSet f (sx ++ py) := by
    ext i
    simp only [B, Set.mem_ofPred_eq, Set.mem_image, mem_factorOccSet_iff, hf, List.length_append,
      sx, py, suffixWord_eq_drop, prefixWord_eq_take, List.length_drop, List.length_take]
    constructor
    · rintro ⟨hi, hgt, hlt, htake⟩
      have hd_le : d ≤ i := by omega
      refine ⟨i - d, ⟨by omega, ?_⟩, by omega⟩
      have hslice : ((x.drop d ++ y.take (k - 1)).drop (i - d)).take k =
          ((x ++ y).drop i).take k := by
        rw [List.drop_append, List.drop_drop, Nat.add_sub_cancel' hd_le]
        have hsub : i - d - (x.length - d) = 0 := by omega
        rw [List.length_drop, hsub, List.drop_zero]
        rw [List.drop_append_of_le_length (by omega)]
        rw [List.take_append, List.take_append, List.take_take]
        congr 1
        rw [List.length_drop]
        rw [Nat.min_eq_left (by omega)]
      rw [hslice, htake]
    · rintro ⟨j, ⟨hj, htake⟩, rfl⟩
      have hlen_sx : (x.drop d).length = min x.length (k - 1) := by simp [d]; omega
      have hlt_j : j < x.length - d := by omega
      have hgt_j : x.length - d < j + k := by omega
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hslice : ((x ++ y).drop (j + d)).take k =
          ((x.drop d ++ y.take (k - 1)).drop j).take k := by
        rw [List.drop_append_of_le_length (by omega), List.drop_append, List.drop_drop]
        have hsub : j - (x.drop d).length = 0 := by simp [d]; omega
        rw [hsub, List.drop_zero, Nat.add_comm d j]
        rw [List.take_append, List.take_append, List.take_take]
        congr 1
        rw [List.length_drop]
        rw [Nat.min_eq_left (by omega)]
      rw [hslice, htake]
  rw [hB_eq, Set.ncard_image_of_injective _ (add_left_injective d)]

/-- Overlapping split formula: when `y.length ≥ k - 1`, every length-`k` factor of `x ++ y ++ z`
lies in `x ++ y` or `y ++ z`, with the overlap counted exactly by `y`. -/
theorem factorOccurrences_append_overlap {k : ℕ} (hk : 0 < k) (f x y z : List α)
    (hf : f.length = k) (hy : k - 1 ≤ y.length) :
    factorOccurrences f (x ++ y ++ z) + factorOccurrences f y =
      factorOccurrences f (x ++ y) + factorOccurrences f (y ++ z) := by
  have h1 := factorOccurrences_append_decomp hk f (x ++ y) z hf
  have h2 := factorOccurrences_append_decomp hk f y z hf
  have hsuff : suffixWord (k - 1) (x ++ y) = suffixWord (k - 1) y := by
    simp only [suffixWord_eq_drop, List.length_append, List.drop_append]
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1
    omega
  rw [h1, h2, hsuff]
  omega

/-- Auxiliary arithmetic: `min (a + b) l = min (a + min b l) l`. -/
private theorem min_add_right_eq_min_add_min (a b l : ℕ) :
    min (a + b) l = min (a + min b l) l := by
  omega

/-- `ThresholdEquiv k l` is a left congruence on words (`k ≥ 1`). -/
theorem thresholdEquiv_append_left {k l : ℕ} (hk : 0 < k) (x : List α) {u v : List α}
    (h : ThresholdEquiv k l u v) : ThresholdEquiv k l (x ++ u) (x ++ v) := by
  refine ⟨prefixWord_append_eq_of_prefixWord_eq h.1, suffixWord_append_left_eq h.2.1, ?_⟩
  rw [factorsAtLeast_eq_iff_min_eq]
  intro f hf
  have hmin := (factorsAtLeast_eq_iff_min_eq.mp h.2.2) f hf
  rw [factorOccurrences_append_decomp hk f x u hf,
    factorOccurrences_append_decomp hk f x v hf, h.1]
  rw [min_add_right_eq_min_add_min, hmin, ← min_add_right_eq_min_add_min]

/-- `ThresholdEquiv k l` is a right congruence on words (`k ≥ 1`). -/
theorem thresholdEquiv_append_right {k l : ℕ} (hk : 0 < k) (y : List α) {u v : List α}
    (h : ThresholdEquiv k l u v) : ThresholdEquiv k l (u ++ y) (v ++ y) := by
  refine ⟨prefixWord_append_right_eq h.1, suffixWord_append_right_eq h.2.1, ?_⟩
  rw [factorsAtLeast_eq_iff_min_eq]
  intro f hf
  have hmin := (factorsAtLeast_eq_iff_min_eq.mp h.2.2) f hf
  rw [factorOccurrences_append_decomp hk f u y hf,
    factorOccurrences_append_decomp hk f v y hf, h.2.1]
  omega

/-- `ThresholdEquiv k l` is a two-sided congruence on words (`k ≥ 1`). -/
theorem thresholdEquiv_context {k l : ℕ} (hk : 0 < k) (x y : List α) {u v : List α}
    (h : ThresholdEquiv k l u v) : ThresholdEquiv k l (x ++ u ++ y) (x ++ v ++ y) :=
  thresholdEquiv_append_right hk y (thresholdEquiv_append_left hk x h)

/-- Words equivalent under `ThresholdEquiv k l` map to the same element of `SyntacticSemigroup L`
whenever `L` is `l`-threshold `k`-testable. -/
theorem homSyntacticSemigroup_eq_of_thresholdEquiv {l k : ℕ} {L : Language α}
    (hL : IsThresholdTestable l k L) {u v : FreeSemigroup α}
    (heq : ThresholdEquiv k l (freeSemigroupToList u) (freeSemigroupToList v)) :
    homSyntacticSemigroup L u = homSyntacticSemigroup L v := by
  rw [homSyntacticSemigroup_eq_iff]
  intro x y
  have hctx := thresholdEquiv_context hL.1 x y heq
  have hne₁ : x ++ freeSemigroupToList u ++ y ≠ [] := by simp
  have hne₂ : x ++ freeSemigroupToList v ++ y ≠ [] := by simp
  exact hL.2 _ _ hne₁ hne₂ hctx

/-! ### Forward direction of Theorem 1: Aperiodicity and Beauquier–Pin identity -/

private theorem replicate_flatten_length (n : ℕ) (w : List α) :
    (List.replicate n w).flatten.length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

private theorem replicate_flatten_append (m n : ℕ) (w : List α) :
    (List.replicate (m + n) w).flatten =
      (List.replicate m w).flatten ++ (List.replicate n w).flatten := by
  rw [List.replicate_add, List.flatten_append]

private theorem replicate_flatten_getElem (n : ℕ) (w : List α) (i : ℕ)
    (hi : i < (List.replicate n w).flatten.length) :
    (List.replicate n w).flatten[i] =
      w[i % w.length]'(by
        have hw : 0 < w.length := by
          rw [replicate_flatten_length] at hi
          by_contra h0
          have : w.length = 0 := by omega
          simp [this] at hi
        exact Nat.mod_lt i hw) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have hw : 0 < w.length := by
      rw [replicate_flatten_length] at hi
      by_contra h0
      have : w.length = 0 := by omega
      simp [this] at hi
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    rw [List.getElem_append]
    split_ifs with hlt
    · congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hi' : i - w.length < (List.replicate n w).flatten.length := by
        rw [List.length_append] at hi; omega
      rw [ih (i - w.length) hi']
      congr 1
      have hge : w.length ≤ i := Nat.le_of_not_lt hlt
      exact (Nat.mod_eq_sub_mod hge).symm

/-- For `w ≠ []` and `m ≥ k + l`, the words `w^m` and `w^{m+1}` are `(k, l)`-threshold
equivalent. -/
theorem thresholdEquiv_powSucc_succ {k l : ℕ} (hk : 0 < k) (w : FreeSemigroup α) :
    ThresholdEquiv k l (freeSemigroupToList (powSucc w (k + l)))
      (freeSemigroupToList (powSucc w (k + l + 1))) := by
  set u := freeSemigroupToList w
  have hu : 0 < u.length := List.length_pos_of_ne_nil (freeSemigroupToList_ne_nil w)
  have hlen1 : (freeSemigroupToList (powSucc w (k + l))).length = (k + l + 1) * u.length := by
    rw [freeSemigroupToList_powSucc, replicate_flatten_length]
  have hlen2 : (freeSemigroupToList (powSucc w (k + l + 1))).length =
      (k + l + 2) * u.length := by
    rw [freeSemigroupToList_powSucc, replicate_flatten_length]
  have hge1 : k - 1 ≤ (freeSemigroupToList (powSucc w (k + l))).length := by
    rw [hlen1]
    have : k + l + 1 ≤ (k + l + 1) * u.length := Nat.le_mul_of_pos_right _ hu
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Prefix of length `k - 1`
    simp only [prefixWord_eq_take, powSucc_succ, freeSemigroupToList_mul]
    exact (List.take_append_of_le_length hge1).symm
  · -- Suffix of length `k - 1`
    simp only [suffixWord_eq_drop]
    rw [powSucc_succ_left, freeSemigroupToList_mul, List.length_append, List.drop_append]
    have hx : (freeSemigroupToList w).drop
        ((freeSemigroupToList w).length +
          (freeSemigroupToList (powSucc w (k + l))).length - (k - 1)) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hx, List.nil_append]
    congr 1
    omega
  · -- Factor occurrences capped at `l`
    rw [factorsAtLeast_eq_iff_min_eq]
    intro f hf
    apply le_antisymm
    · -- `w^{k+l}` is a prefix of `w^{k+l+1}` so has ≤ occurrences
      refine min_le_min_right l ?_
      rw [factorOccurrences_eq_ncard, factorOccurrences_eq_ncard]
      apply Set.ncard_le_ncard _ (factorOccSet_finite f _)
      intro i hi
      simp only [mem_factorOccSet_iff, hf, powSucc_succ, freeSemigroupToList_mul,
        List.length_append] at hi ⊢
      refine ⟨by omega, ?_⟩
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      exact hi.2
    · -- If `f` occurs in `w^{k+l+1}`, it already occurs at least `l` times in `w^{k+l}`
      by_cases h0 : factorOccurrences f (freeSemigroupToList (powSucc w (k + l + 1))) = 0
      · rw [h0, Nat.zero_min]
        exact Nat.zero_le _
      · have hne : (factorOccSet f (freeSemigroupToList (powSucc w (k + l + 1)))).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact h0 (by rw [factorOccurrences_eq_ncard, hemp, Set.ncard_empty])
        obtain ⟨i₀, hi₀⟩ := hne
        rw [mem_factorOccSet_iff, hf] at hi₀
        set r := i₀ % u.length
        have hr : r < u.length := Nat.mod_lt i₀ hu
        -- The `l` positions `r + t * u.length` (`t < l`) lie in `factorOccSet f (powSucc w (k+l))`
        let S : Finset ℕ := (Finset.range l).image fun t => r + t * u.length
        have hS_sub : (S : Set ℕ) ⊆ factorOccSet f (freeSemigroupToList (powSucc w (k + l))) := by
          intro pos hpos
          simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, S] at hpos
          obtain ⟨t, ht, rfl⟩ := hpos
          rw [mem_factorOccSet_iff, hf]
          have hbound :
              r + t * u.length + k ≤ (freeSemigroupToList (powSucc w (k + l))).length := by
            rw [hlen1]
            have hk1 : k ≤ k * u.length := Nat.le_mul_of_pos_right k hu
            have ht1 : t + 1 ≤ l := ht
            nlinarith
          refine ⟨hbound, ?_⟩
          rw [← hi₀.2]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop]; omega
          · intro j hj1 hj2
            simp only [List.getElem_take, List.getElem_drop, freeSemigroupToList_powSucc]
            rw [replicate_flatten_getElem, replicate_flatten_getElem]
            congr 1
            have hmod : (r + t * u.length + j) % u.length = (i₀ + j) % u.length := by
              rw [show r + t * u.length + j = (r + j) + t * u.length by omega,
                Nat.add_mul_mod_self_right, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            exact hmod
        have hcard : S.card = l := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_range l
          · intro t₁ t₂ ht
            dsimp only at ht
            have : t₁ * u.length = t₂ * u.length := Nat.add_left_cancel ht
            exact Nat.eq_of_mul_eq_mul_right hu this
        have hle : l ≤ factorOccurrences f (freeSemigroupToList (powSucc w (k + l))) := by
          rw [factorOccurrences_eq_ncard]
          calc
            l = S.card := hcard.symm
            _ = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
            _ ≤ (factorOccSet f (freeSemigroupToList (powSucc w (k + l)))).ncard :=
              Set.ncard_le_ncard hS_sub (factorOccSet_finite _ _)
        exact le_trans (min_le_right _ _) (le_min hle le_rfl)

/-- Forward direction of Theorem 1 (aperiodicity): every locally threshold testable language has
an aperiodic syntactic semigroup. -/
theorem isAperiodic_syntacticSemigroup_of_ltt {L : Language α}
    (hL : IsLocallyThresholdTestable L) : IsAperiodicSemigroup (SyntacticSemigroup L) := by
  obtain ⟨l, k, hlk⟩ := hL
  intro s
  obtain ⟨w, rfl⟩ := homSyntacticSemigroup_surjective L s
  refine ⟨k + l, ?_⟩
  rw [← map_powSucc, ← map_powSucc]
  exact (homSyntacticSemigroup_eq_of_thresholdEquiv hlk
    (thresholdEquiv_powSucc_succ hlk.1 w)).symm

/-- Forward direction of Theorem 1 (Beauquier–Pin identity (1)): every locally threshold testable
language's syntactic semigroup satisfies `e a f u e b f = e b f u e a f` for idempotents `e, f`. -/
theorem satisfiesBPIdentity_syntacticSemigroup_of_ltt {L : Language α}
    (hL : IsLocallyThresholdTestable L) : SatisfiesBPIdentity (SyntacticSemigroup L) := by
  obtain ⟨l, k, hlk⟩ := hL
  intro e f a u b he hf
  obtain ⟨we, rfl⟩ := homSyntacticSemigroup_surjective L e
  obtain ⟨wf, rfl⟩ := homSyntacticSemigroup_surjective L f
  obtain ⟨wa, rfl⟩ := homSyntacticSemigroup_surjective L a
  obtain ⟨wu, rfl⟩ := homSyntacticSemigroup_surjective L u
  obtain ⟨wb, rfl⟩ := homSyntacticSemigroup_surjective L b
  set E := powSucc we k
  set F := powSucc wf k
  have hE : homSyntacticSemigroup L E = homSyntacticSemigroup L we := by
    rw [map_powSucc, powSucc_eq_of_isIdempotentElem he]
  have hF : homSyntacticSemigroup L F = homSyntacticSemigroup L wf := by
    rw [map_powSucc, powSucc_eq_of_isIdempotentElem hf]
  have hElen : k - 1 ≤ (freeSemigroupToList E).length := by
    rw [freeSemigroupToList_powSucc, replicate_flatten_length]
    have hpos := List.length_pos_of_ne_nil (freeSemigroupToList_ne_nil we)
    have : k + 1 ≤ (k + 1) * (freeSemigroupToList we).length := Nat.le_mul_of_pos_right _ hpos
    omega
  have hFlen : k - 1 ≤ (freeSemigroupToList F).length := by
    rw [freeSemigroupToList_powSucc, replicate_flatten_length]
    have hpos := List.length_pos_of_ne_nil (freeSemigroupToList_ne_nil wf)
    have : k + 1 ≤ (k + 1) * (freeSemigroupToList wf).length := Nat.le_mul_of_pos_right _ hpos
    omega
  set W₁ := E * wa * F * wu * E * wb * F
  set W₂ := E * wb * F * wu * E * wa * F
  have hW : homSyntacticSemigroup L W₁ = homSyntacticSemigroup L W₂ := by
    apply homSyntacticSemigroup_eq_of_thresholdEquiv hlk
    set sE := freeSemigroupToList E
    set sF := freeSemigroupToList F
    set sA := freeSemigroupToList wa
    set sU := freeSemigroupToList wu
    set sB := freeSemigroupToList wb
    have hW1 : freeSemigroupToList W₁ = sE ++ sA ++ sF ++ sU ++ sE ++ sB ++ sF := by
      simp only [W₁, freeSemigroupToList_mul, sE, sF, sA, sU, sB]
    have hW2 : freeSemigroupToList W₂ = sE ++ sB ++ sF ++ sU ++ sE ++ sA ++ sF := by
      simp only [W₂, freeSemigroupToList_mul, sE, sF, sA, sU, sB]
    refine ⟨?_, ?_, ?_⟩
    · simp only [prefixWord_eq_take, hW1, hW2, List.append_assoc]
      rw [List.take_append_of_le_length hElen, List.take_append_of_le_length hElen]
    · simp only [suffixWord_eq_drop, hW1, hW2]
      have hd1 : ((sE ++ sA ++ sF ++ sU ++ sE ++ sB) ++ sF).drop
          (((sE ++ sA ++ sF ++ sU ++ sE ++ sB) ++ sF).length - (k - 1)) =
          sF.drop (sF.length - (k - 1)) := by
        rw [List.length_append, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append]
        congr 1; omega
      have hd2 : ((sE ++ sB ++ sF ++ sU ++ sE ++ sA) ++ sF).drop
          (((sE ++ sB ++ sF ++ sU ++ sE ++ sA) ++ sF).length - (k - 1)) =
          sF.drop (sF.length - (k - 1)) := by
        rw [List.length_append, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append]
        congr 1; omega
      rw [hd1, hd2]
    · rw [factorsAtLeast_eq_iff_min_eq]
      intro g hg
      congr 1
      -- Both `W₁` and `W₂` have the exact same occurrences of every length-`k` factor `g`
      rw [hW1, hW2]
      have h1a := factorOccurrences_append_overlap hlk.1 g (sE ++ sA) sF (sU ++ sE ++ sB ++ sF)
        hg hFlen
      have h1b := factorOccurrences_append_overlap hlk.1 g (sF ++ sU) sE (sB ++ sF) hg hElen
      have h2a := factorOccurrences_append_overlap hlk.1 g (sE ++ sB) sF (sU ++ sE ++ sA ++ sF)
        hg hFlen
      have h2b := factorOccurrences_append_overlap hlk.1 g (sF ++ sU) sE (sA ++ sF) hg hElen
      simp only [List.append_assoc] at h1a h1b h2a h2b ⊢
      omega
  simpa only [W₁, W₂, map_mul, hE, hF] using hW

/-- Over a finite alphabet, every locally threshold testable language is regular (has finite
syntactic semigroup). -/
theorem isRegular_of_ltt [Finite α] {L : Language α}
    (hL : IsLocallyThresholdTestable L) : L.IsRegular := by
  classical
  obtain ⟨l, k, hlk⟩ := hL
  let _ : Fintype α := Fintype.ofFinite α
  let Pref := { x : List α // x.length ≤ k - 1 }
  let Fac := { f : List α // f.length = k }
  have hfinPref : Finite Pref := by
    let e : Pref → Fin k × (Fin k → Option α) := fun x =>
      (⟨x.1.length, by have := x.2; have := hlk.1; omega⟩, fun i => x.1[i.1]?)
    refine Finite.of_injective e fun x y hxy => ?_
    apply Subtype.ext
    have hlen : x.1.length = y.1.length := congrArg (fun p => p.1.1) hxy
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hopt : x.1[i]? = y.1[i]? :=
      congrFun (congrArg Prod.snd hxy) ⟨i, by have := x.2; have := hlk.1; omega⟩
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hopt
    exact Option.some.inj hopt
  have hfinFac : Finite Fac := by
    let e : Fac → (Fin k → α) := fun f i => f.1[i.1]'(by rw [f.2]; exact i.2)
    refine Finite.of_injective e fun f g hfg => ?_
    apply Subtype.ext
    apply List.ext_getElem (f.2.trans g.2.symm)
    intro i hi1 hi2
    exact congrFun hfg ⟨i, by rw [← f.2]; exact hi1⟩
  let Sig := Pref × Pref × (Fac → Fin (l + 1))
  have hfinSig : Finite Sig := inferInstance
  let sigOf : FreeSemigroup α → Sig := fun w =>
    let s := freeSemigroupToList w
    (⟨prefixWord (k - 1) s, by simp [prefixWord_eq_take]⟩,
     ⟨suffixWord (k - 1) s, by simp [suffixWord_eq_drop]; omega⟩,
     fun f => ⟨min (factorOccurrences f.1 s) l, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have hker : ∀ u v : FreeSemigroup α, sigOf u = sigOf v →
      homSyntacticSemigroup L u = homSyntacticSemigroup L v := by
    intro u v huv
    apply homSyntacticSemigroup_eq_of_thresholdEquiv hlk
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg (fun p => p.1.1) huv
    · exact congrArg (fun p => p.2.1.1) huv
    · rw [factorsAtLeast_eq_iff_min_eq]
      intro f hf
      have hfun := congrArg (fun p => (p.2.2 ⟨f, hf⟩).1) huv
      exact hfun
  let g : Set.range sigOf → SyntacticSemigroup L := fun y =>
    homSyntacticSemigroup L y.2.choose
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨w, rfl⟩ := homSyntacticSemigroup_surjective L q
    let y : Set.range sigOf := ⟨sigOf w, w, rfl⟩
    exact ⟨y, hker _ _ y.2.choose_spec⟩
  exact isRegular_of_finite_syntacticSemigroup (Finite.of_surjective g hsurj)

end FactorArithmetic

end Papers.arxiv_2011_06262
