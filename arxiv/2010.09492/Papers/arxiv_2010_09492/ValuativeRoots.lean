module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Examples on the sharpness of an
   inequality about multiplicities over hyperfields", arXiv:2010.09492 (v1),
   https://arxiv.org/abs/2010.09492, DOI: https://doi.org/10.13140/RG.2.2.22666.70089. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_09492.Valuations
public import Papers.arxiv_2010_09492.SignChanges
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Multiset.Powerset

/-!
# Hypersymmetric Polynomials and Root Multiplicities over Valuative Hyperfields

This module develops the general valuative-hyperfield root and multiplicity theory underlying
Theorem 3.2.4, Corollary 3.2.5, and Remark 3.2.6 of Ziqi Liu's preprint *Examples on the sharpness
of an inequality about multiplicities over hyperfields* (`arXiv:2010.09492v1`) under standard Lean
axioms:

1. **Elementary hypersymmetric polynomials (`HyperPoly.elemSymHyp`)**:
   `⊞_{e_1 < ⋯ < e_i} a_{e_1} ⋯ a_{e_i}` over any Krasner hyperfield `F`, permutation invariance
   under `Equiv.Perm (Fin n)`, Pascal recursion under `Fin.cons`, and compatibility with linear
   hypermultiplication `(T - x) ⊞_mul q`.
2. **Corner characterization and uniqueness over `ValuativeHyperfield Γ`**:
   exact evaluation of `elemSymHyp a i` for antitone `a : Fin n → ValuativeHyperfield Γ` in terms
   of prefix products `prefixProd a i` and strict jumps `a_i < a_{i-1}`, yielding uniqueness of
   root tuples up to index permutation over every `ValuativeHyperfield Γ`.
3. **Quotient characterization and multiplicity formula over `ValuativeHyperfield Γ`**:
   necessary and sufficient conditions for `p ∈ (T - x) ⊞_mul q` when `p` admits a valuative root
   tuple `a`, proving `mult x p = #{j : Fin n | a j = x}` for all `x : ValuativeHyperfield Γ`.

## Main declarations

- `Papers.arxiv_2010_09492.HyperPoly.elemSymHyp`: elementary hypersymmetric set
  `⊞_{e_1 < ⋯ < e_i} a_{e_1} ⋯ a_{e_i}` (Theorem 3.2.4(1)).
- `Papers.arxiv_2010_09492.HyperPoly.exists_perm_of_mem_elemSymHyp_valuative`: uniqueness of
  valuative root tuples up to permutation of indices (Theorem 3.2.4(1) & Remark 3.2.6).
- `Papers.arxiv_2010_09492.HyperPoly.mult_eq_card_of_mem_elemSymHyp_valuative`: exact root
  multiplicity formula `mult x p = #{j | a j = x}` over any `ValuativeHyperfield Γ`
  (Theorem 3.2.4(2) & Remark 3.2.6).

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`), Section 3.2:
  - `HyperPoly.elemSymHyp`, `HyperPoly.exists_perm_of_mem_elemSymHyp_valuative`,
    `HyperPoly.mult_eq_card_of_mem_elemSymHyp_valuative` (Theorem 3.2.4 & Remark 3.2.6).
-/

public section

namespace Papers.arxiv_2010_09492

namespace HyperPoly

/-! ### 1. Elementary Hypersymmetric Polynomials (`elemSymHyp`) -/

/-- The `i`-th elementary hypersymmetric set `⊞_{e_1 < ⋯ < e_i} a_{e_1} ⋯ a_{e_i}` of a tuple
`a : Fin n → F` over a Krasner hyperfield `F`. -/
def elemSymHyp {F : Type*} [KrasnerHyperfield F] {n : ℕ} (a : Fin n → F) (i : ℕ) : Set F :=
  haddList (((List.finRange n).sublistsLen i).map (fun s ↦ (s.map a).prod))

/-- Definitional unfolding of `elemSymHyp`. -/
theorem elemSymHyp_def {F : Type*} [KrasnerHyperfield F] {n : ℕ} (a : Fin n → F) (i : ℕ) :
    elemSymHyp a i =
      haddList (((List.finRange n).sublistsLen i).map (fun s ↦ (s.map a).prod)) := by rfl

private lemma sublistsLen_map_aux {α β : Type*} (f : α → β) :
    ∀ (k : ℕ) (l : List α), (l.map f).sublistsLen k = (l.sublistsLen k).map (List.map f)
  | 0, _ => by simp
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
    rw [List.map_cons, List.sublistsLen_succ_cons, List.sublistsLen_succ_cons, List.map_append,
      sublistsLen_map_aux f (k + 1) xs, sublistsLen_map_aux f k xs, List.map_map, List.map_map]
    rfl

private lemma elemSymHyp_eq_ofFn_sublistsLen {F : Type*} [KrasnerHyperfield F] {n : ℕ}
    (a : Fin n → F) (i : ℕ) :
    elemSymHyp a i = haddList (((List.ofFn a).sublistsLen i).map List.prod) := by
  dsimp [elemSymHyp]
  rw [List.ofFn_eq_map, sublistsLen_map_aux, List.map_map]
  rfl

/-- `0`-th elementary hypersymmetric set is `{1}`. -/
@[simp] theorem elemSymHyp_zero {F : Type*} [KrasnerHyperfield F] {n : ℕ} (a : Fin n → F) :
    elemSymHyp a 0 = {1} := by
  rw [elemSymHyp_eq_ofFn_sublistsLen, List.sublistsLen_zero, List.map_singleton, List.prod_nil,
    haddList_singleton]

/-- Elementary hypersymmetric set of degree `i > n` is `{0}`. -/
@[simp] theorem elemSymHyp_of_gt {F : Type*} [KrasnerHyperfield F] {n : ℕ} (a : Fin n → F)
    {i : ℕ} (hi : n < i) : elemSymHyp a i = {0} := by
  rw [elemSymHyp_eq_ofFn_sublistsLen, List.sublistsLen_of_length_lt (by simpa using hi),
    List.map_nil, haddList_nil]

/-- `n`-th elementary hypersymmetric set of `a : Fin n → F` is `{(List.ofFn a).prod}`. -/
@[simp] theorem elemSymHyp_self {F : Type*} [KrasnerHyperfield F] {n : ℕ} (a : Fin n → F) :
    elemSymHyp a n = {(List.ofFn a).prod} := by
  let l := List.ofFn a
  have hlen : n = l.length := List.length_ofFn.symm
  rw [elemSymHyp_eq_ofFn_sublistsLen]
  change haddList ((l.sublistsLen n).map List.prod) = {l.prod}
  rw [hlen, List.sublistsLen_length, List.map_singleton, haddList_singleton]

/-- Every `elemSymHyp a i` is nonempty. -/
theorem elemSymHyp_nonempty {F : Type*} [KrasnerHyperfield F] {n : ℕ} (a : Fin n → F) (i : ℕ) :
    (elemSymHyp a i).Nonempty :=
  haddList_nonempty _

/-- Permutation invariance of `elemSymHyp` under `Equiv.Perm (Fin n)`. -/
theorem elemSymHyp_comp_perm {F : Type*} [KrasnerHyperfield F] {n : ℕ} (a : Fin n → F)
    (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    elemSymHyp (a ∘ σ) i = elemSymHyp a i := by
  rw [elemSymHyp_eq_ofFn_sublistsLen, elemSymHyp_eq_ofFn_sublistsLen]
  have hfin_perm : ((List.finRange n).map σ).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
      (List.nodup_finRange n)).mpr fun j ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  have hofFn_perm : (List.ofFn (a ∘ σ)).Perm (List.ofFn a) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
    exact hfin_perm.map a
  have hpow_perm := (Multiset.powersetCardAux_perm (n := i) hofFn_perm).map Multiset.prod
  have hconv : ∀ l : List F,
      (Multiset.powersetCardAux i l).map Multiset.prod = (l.sublistsLen i).map List.prod := by
    intro l
    rw [Multiset.powersetCardAux_eq_map_coe, List.map_map]
    refine List.map_congr_left fun s _ ↦ Multiset.prod_coe s
  rw [hconv, hconv] at hpow_perm
  exact haddList_perm hpow_perm

/-- Pascal recursion for `elemSymHyp` on `Fin.cons x a'`. -/
theorem elemSymHyp_cons {F : Type*} [KrasnerHyperfield F] {n : ℕ} (x : F) (a' : Fin n → F)
    (k : ℕ) :
    elemSymHyp (Fin.cons x a') (k + 1) =
      haddSet (elemSymHyp a' (k + 1)) ((x * ·) '' elemSymHyp a' k) := by
  rw [elemSymHyp_eq_ofFn_sublistsLen, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.sublistsLen_succ_cons, List.map_append,
    haddList_append, ← elemSymHyp_eq_ofFn_sublistsLen, List.map_map]
  congr 1
  rw [elemSymHyp_eq_ofFn_sublistsLen, image_mul_left_haddList]
  congr 1
  simp [Function.comp_def]

/-- Multiplying a monic degree-`n` polynomial with hypersymmetric roots `a'` by `T - x` produces
hypersymmetric roots `Fin.cons (-x) a'`. -/
theorem mem_elemSymHyp_cons_of_mem_hmul {F : Type*} [KrasnerHyperfield F] {n : ℕ}
    {p q : HyperPoly F} {x : F} {a' : Fin n → F} (hq_deg : q.deg = n) (hq_monic : q.coeff n = 1)
    (hqa : ∀ i : ℕ, 1 ≤ i → i ≤ n → q.coeff (n - i) ∈ elemSymHyp a' i)
    (hpq : p ∈ (X_sub_C x).hmul q) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → p.coeff (n + 1 - i) ∈ elemSymHyp (Fin.cons (-x) a') i := by
  rcases (mem_hmul_X_sub_C_iff x p q).mp hpq with ⟨hp_deg, hp0, hpmid, hptop⟩
  intro i hi1 hi2
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
  rw [elemSymHyp_cons]
  rcases eq_or_lt_of_le hi2 with heq | hlt
  · have hk : k = n := by omega
    rw [hk, Nat.sub_self, hp0, elemSymHyp_of_gt a' (Nat.lt_succ_self n)]
    have hq0 : q.coeff 0 ∈ elemSymHyp a' n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [hq_monic, elemSymHyp_zero]; exact Set.mem_singleton 1
      · simpa using hqa n (Nat.pos_of_ne_zero hn0) le_rfl
    refine mem_haddSet_iff.mpr ⟨0, Set.mem_singleton 0, -x * q.coeff 0, ⟨q.coeff 0, hq0, rfl⟩, ?_⟩
    rw [Polygroup.zero_hadd]
    exact Set.mem_singleton _
  · have hk_lt : k < n := by omega
    have hidx : n + 1 - (k + 1) = n - k := by omega
    rw [hidx]
    have hmem := hpmid (n - k) (by omega) (by omega)
    have hsub : n - k - 1 = n - (k + 1) := by omega
    rw [hsub, AddCanonicalHypergroup.hadd_comm] at hmem
    have hleft : q.coeff (n - (k + 1)) ∈ elemSymHyp a' (k + 1) := hqa (k + 1) (by omega) (by omega)
    have hright : q.coeff (n - k) ∈ elemSymHyp a' k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Nat.sub_zero, hq_monic, elemSymHyp_zero]
        exact Set.mem_singleton 1
      · exact hqa k (Nat.pos_of_ne_zero hk0) hk_lt.le
    exact mem_haddSet_iff.mpr ⟨q.coeff (n - (k + 1)), hleft, -x * q.coeff (n - k),
      ⟨q.coeff (n - k), hright, rfl⟩, hmem⟩

/-! ### 2. Sorted Corner Characterization and Uniqueness over `ValuativeHyperfield Γ` -/

section ValuativeOrder
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma vf_mul_le_mul_left (c : ValuativeHyperfield Γ) {a b : ValuativeHyperfield Γ}
    (hab : a ≤ b) : c * a ≤ c * b := by
  rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe c with rfl | ⟨gc, rfl⟩
  · simp
  · rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe a with rfl | ⟨ga, rfl⟩
    · rw [MulZeroClass.mul_zero]; exact ValuativeHyperfield.zero_le _
    · rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe b with rfl | ⟨gb, rfl⟩
      · exact absurd (le_antisymm hab (ValuativeHyperfield.zero_le _))
          (ValuativeHyperfield.ofCoe_ne_zero ga)
      · rw [← ValuativeHyperfield.ofCoe_add, ← ValuativeHyperfield.ofCoe_add,
          ValuativeHyperfield.ofCoe_le_ofCoe]
        simpa [add_comm] using add_le_add_left (ValuativeHyperfield.ofCoe_le_ofCoe.mp hab) gc

private lemma vf_mul_lt_mul_left {c : ValuativeHyperfield Γ} (hc : c ≠ 0)
    {a b : ValuativeHyperfield Γ} (hab : a < b) : c * a < c * b := by
  rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe c with rfl | ⟨gc, rfl⟩
  · exact absurd rfl hc
  · rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe a with rfl | ⟨ga, rfl⟩
    · rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe b with rfl | ⟨gb, rfl⟩
      · exact absurd rfl hab.ne
      · rw [MulZeroClass.mul_zero, ← ValuativeHyperfield.ofCoe_add]
        exact lt_of_le_of_ne (ValuativeHyperfield.zero_le _)
          (ValuativeHyperfield.ofCoe_ne_zero _).symm
    · rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe b with rfl | ⟨gb, rfl⟩
      · exact absurd hab (not_lt_of_ge (ValuativeHyperfield.zero_le _))
      · rw [← ValuativeHyperfield.ofCoe_add, ← ValuativeHyperfield.ofCoe_add,
          ValuativeHyperfield.ofCoe_lt_ofCoe]
        simpa [add_comm] using add_lt_add_left (ValuativeHyperfield.ofCoe_lt_ofCoe.mp hab) gc

private lemma vf_mul_le_mul {a b c d : ValuativeHyperfield Γ} (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  (vf_mul_le_mul_left a hcd).trans (by simpa [mul_comm] using vf_mul_le_mul_left d hab)

/-- Prefix product `a_0 * a_1 * ⋯ * a_{i-1}` of the first `i` entries of `a : Fin n → F`. -/
def prefixProd {F : Type*} [Monoid F] {n : ℕ} (a : Fin n → F) (i : ℕ) : F :=
  ((List.ofFn a).take i).prod

/-- Definitional unfolding of `prefixProd`. -/
theorem prefixProd_def {F : Type*} [Monoid F] {n : ℕ} (a : Fin n → F) (i : ℕ) :
    prefixProd a i = ((List.ofFn a).take i).prod := by rfl

/-- Empty prefix product equals `1`. -/
@[simp] theorem prefixProd_zero {F : Type*} [Monoid F] {n : ℕ} (a : Fin n → F) :
    prefixProd a 0 = 1 := by rfl

/-- Full prefix product of length `n` equals `(List.ofFn a).prod`. -/
theorem prefixProd_self {F : Type*} [Monoid F] {n : ℕ} (a : Fin n → F) :
    prefixProd a n = (List.ofFn a).prod := by
  dsimp [prefixProd]
  rw [List.take_of_length_le (by simp)]

private lemma prefixProd_succ_cons {F : Type*} [Monoid F] {n : ℕ} (a : Fin (n + 1) → F) (k : ℕ) :
    prefixProd a (k + 1) = a 0 * prefixProd (Fin.tail a) k := by
  dsimp [prefixProd]
  rw [List.ofFn_succ, List.take_succ_cons, List.prod_cons]
  rfl

/-- Right-step recursion `prefixProd a (i + 1) = prefixProd a i * a ⟨i, hi⟩` for `i < n`. -/
theorem prefixProd_succ {F : Type*} [CommMonoid F] {n : ℕ} (a : Fin n → F) {i : ℕ}
    (hi : i < n) : prefixProd a (i + 1) = prefixProd a i * a ⟨i, hi⟩ := by
  dsimp [prefixProd]
  have hlen : i < (List.ofFn a).length := by simpa using hi
  rw [List.take_succ_eq_append_getElem hlen, List.prod_append, List.prod_singleton,
    List.getElem_ofFn]

private lemma prefixProd_ne_zero_of_antitone {n : ℕ} {a : Fin n → ValuativeHyperfield Γ}
    (ha : Antitone a) {i : ℕ} (hi : i ≤ n)
    (hpos : ∀ (h1 : 1 ≤ i), a ⟨i - 1, by omega⟩ ≠ 0) :
    prefixProd a i ≠ 0 := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < n := by omega
    rw [prefixProd_succ a hk_lt]
    have hak : a ⟨k, hk_lt⟩ ≠ 0 := hpos (by omega)
    refine mul_ne_zero (ih hk_lt.le fun hk1 ↦ ?_) hak
    intro h0
    have hle : a ⟨k, hk_lt⟩ ≤ a ⟨k - 1, by omega⟩ := ha (Fin.mk_le_mk.mpr (by omega))
    rw [h0] at hle
    exact hak (le_antisymm hle (ValuativeHyperfield.zero_le _))

/-- Exact evaluation of `elemSymHyp a i` for antitone `a : Fin n → ValuativeHyperfield Γ`:
at `i = n` or at a strict jump `a_i < a_{i-1}` it is `{prefixProd a i}`, and at a repeated boundary
`a_i = a_{i-1}` it is `{z | z ≤ prefixProd a i}`. -/
theorem elemSymHyp_of_antitone {n : ℕ} {a : Fin n → ValuativeHyperfield Γ} (ha : Antitone a)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    elemSymHyp a i =
      if h : i < n then
        if a ⟨i, h⟩ < a ⟨i - 1, by omega⟩ then {prefixProd a i} else {z | z ≤ prefixProd a i}
      else {prefixProd a i} := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have ha_cons : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    have ha'_anti : Antitone (Fin.tail a) := fun _ _ hj ↦ ha (Fin.succ_le_succ_iff.mpr hj)
    rcases eq_or_lt_of_le hi2 with rfl | hi_lt
    · rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl _)), elemSymHyp_self, prefixProd_self]
    · rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
      have hk_lt : k < n := by omega
      have hexp : elemSymHyp a (k + 1) =
          haddSet (elemSymHyp (Fin.tail a) (k + 1))
            ((a 0 * ·) '' elemSymHyp (Fin.tail a) k) := by
        conv_lhs => rw [ha_cons]
        exact elemSymHyp_cons (a 0) (Fin.tail a) k
      rw [hexp, prefixProd_succ_cons]
      have hih_hi := ih ha'_anti (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n)
      have hright_bound : ∀ u ∈ elemSymHyp (Fin.tail a) (k + 1),
          u ≤ prefixProd (Fin.tail a) (k + 1) := by
        intro u hu
        rw [hih_hi] at hu
        split_ifs at hu
        · rw [Set.mem_singleton_iff.mp hu]
        · exact hu
        · rw [Set.mem_singleton_iff.mp hu]
      have hmax_mem_hi : prefixProd (Fin.tail a) (k + 1) ∈ elemSymHyp (Fin.tail a) (k + 1) := by
        rw [hih_hi]
        split_ifs <;> simp
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Nat.add_sub_cancel, elemSymHyp_zero, Set.image_singleton, mul_one,
          prefixProd_zero]
        have hp1 : prefixProd (Fin.tail a) 1 = a ⟨1, hi_lt⟩ := by
          rw [prefixProd_succ (Fin.tail a) hk_lt, prefixProd_zero, one_mul]; rfl
        have ha1_le : a ⟨1, hi_lt⟩ ≤ a 0 := ha (Fin.zero_le _)
        split_ifs with hjump
        · have hjump' : a ⟨1, hi_lt⟩ < a 0 := hjump
          ext z
          simp only [mem_haddSet_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, hu, _, rfl, hzu⟩
            have hu_lt : u < a 0 := (hright_bound u hu).trans_lt (hp1 ▸ hjump')
            rw [ValuativeHyperfield.hadd_of_ne hu_lt.ne, max_eq_right hu_lt.le,
              Set.mem_singleton_iff] at hzu
            exact hzu
          · rintro rfl
            refine ⟨a ⟨1, hi_lt⟩, hp1 ▸ hmax_mem_hi, a 0, rfl, ?_⟩
            rw [ValuativeHyperfield.hadd_of_ne hjump'.ne, max_eq_right hjump'.le]
            exact Set.mem_singleton _
        · have hjump' : ¬ a ⟨1, hi_lt⟩ < a 0 := hjump
          have ha1_eq : a ⟨1, hi_lt⟩ = a 0 := le_antisymm ha1_le (not_lt.mp hjump')
          ext z
          simp only [mem_haddSet_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨u, hu, _, rfl, hzu⟩
            have hu_le : u ≤ a 0 := (hright_bound u hu).trans (hp1 ▸ ha1_le)
            rw [ValuativeHyperfield.mem_hadd_iff] at hzu
            rcases hzu with ⟨rfl, hzu⟩ | ⟨_, rfl⟩
            · exact hzu.trans hu_le
            · exact max_le hu_le le_rfl
          · intro hz
            refine ⟨a 0, ha1_eq ▸ hp1 ▸ hmax_mem_hi, a 0, rfl, ?_⟩
            rw [ValuativeHyperfield.hadd_self]
            exact hz
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hih_lo := ih ha'_anti hk1 hk_lt.le
        rw [dite_eq_left_of_eq_true (eq_true hk_lt)] at hih_lo
        have hjump_iff : (Fin.tail a ⟨k, hk_lt⟩ < Fin.tail a ⟨k - 1, by omega⟩) ↔
            (a ⟨k + 1, hi_lt⟩ < a ⟨k, by omega⟩) := by
          have h1 : Fin.tail a ⟨k, hk_lt⟩ = a ⟨k + 1, hi_lt⟩ := rfl
          have h2 : Fin.tail a ⟨k - 1, by omega⟩ = a ⟨k, by omega⟩ := by
            simp [Fin.tail, Nat.sub_add_cancel hk1]
          rw [h1, h2]
        split_ifs with hjump
        · have hjump' : a ⟨k + 1, hi_lt⟩ < a ⟨k, by omega⟩ := hjump
          have hih_lo' : elemSymHyp (Fin.tail a) k = {prefixProd (Fin.tail a) k} := by
            rw [hih_lo]
            split_ifs with hj
            · rfl
            · exact absurd (hjump_iff.mpr hjump') hj
          rw [hih_lo', Set.image_singleton]
          have hp_ne : prefixProd (Fin.tail a) k ≠ 0 := by
            refine prefixProd_ne_zero_of_antitone ha'_anti hk_lt.le fun _ ↦ ?_
            have heq : Fin.tail a ⟨k - 1, by omega⟩ = a ⟨k, by omega⟩ := by
              simp [Fin.tail, Nat.sub_add_cancel hk1]
            rw [heq]
            exact fun h0 ↦ absurd (h0 ▸ hjump') (not_lt_of_ge (ValuativeHyperfield.zero_le _))
          have hstrict : prefixProd (Fin.tail a) (k + 1) < a 0 * prefixProd (Fin.tail a) k := by
            rw [prefixProd_succ (Fin.tail a) hk_lt]
            have htail_lt : Fin.tail a ⟨k, hk_lt⟩ < a 0 :=
              hjump'.trans_le (ha (Fin.zero_le _))
            calc prefixProd (Fin.tail a) k * Fin.tail a ⟨k, hk_lt⟩
                < prefixProd (Fin.tail a) k * a 0 := vf_mul_lt_mul_left hp_ne htail_lt
              _ = a 0 * prefixProd (Fin.tail a) k := mul_comm _ _
          ext z
          simp only [mem_haddSet_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, hu, _, rfl, hzu⟩
            have hu_lt : u < a 0 * prefixProd (Fin.tail a) k :=
              (hright_bound u hu).trans_lt hstrict
            rw [ValuativeHyperfield.hadd_of_ne hu_lt.ne, max_eq_right hu_lt.le,
              Set.mem_singleton_iff] at hzu
            exact hzu
          · rintro rfl
            obtain ⟨u, hu⟩ := elemSymHyp_nonempty (Fin.tail a) (k + 1)
            have hu_lt : u < a 0 * prefixProd (Fin.tail a) k :=
              (hright_bound u hu).trans_lt hstrict
            refine ⟨u, hu, a 0 * prefixProd (Fin.tail a) k, rfl, ?_⟩
            rw [ValuativeHyperfield.hadd_of_ne hu_lt.ne, max_eq_right hu_lt.le]
            exact Set.mem_singleton _
        · have hjump' : ¬ a ⟨k + 1, hi_lt⟩ < a ⟨k, by omega⟩ := hjump
          have hih_lo' : elemSymHyp (Fin.tail a) k = {z | z ≤ prefixProd (Fin.tail a) k} := by
            rw [hih_lo]
            split_ifs with hj
            · exact absurd (hjump_iff.mp hj) hjump'
            · rfl
          rw [hih_lo']
          have hp_le : prefixProd (Fin.tail a) (k + 1) ≤ a 0 * prefixProd (Fin.tail a) k := by
            rw [prefixProd_succ (Fin.tail a) hk_lt, mul_comm]
            exact vf_mul_le_mul (ha (Fin.zero_le _)) le_rfl
          ext z
          simp only [mem_haddSet_iff, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨u, hu, _, ⟨w, hw, rfl⟩, hzu⟩
            have hu_le : u ≤ a 0 * prefixProd (Fin.tail a) k := (hright_bound u hu).trans hp_le
            have hw_le : a 0 * w ≤ a 0 * prefixProd (Fin.tail a) k := vf_mul_le_mul_left (a 0) hw
            rw [ValuativeHyperfield.mem_hadd_iff] at hzu
            rcases hzu with ⟨rfl, hzu⟩ | ⟨_, rfl⟩
            · exact hzu.trans hu_le
            · exact max_le hu_le hw_le
          · intro hz
            rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe (a 0) with ha0 | ⟨g0, ha0⟩
            · rw [ha0, MulZeroClass.zero_mul] at hz
              have hz0 : z = 0 := le_antisymm hz (ValuativeHyperfield.zero_le _)
              subst hz0
              obtain ⟨u, hu⟩ := elemSymHyp_nonempty (Fin.tail a) (k + 1)
              have hu0 : u = 0 := le_antisymm ((hright_bound u hu).trans
                (by simpa [ha0] using hp_le)) (ValuativeHyperfield.zero_le _)
              subst hu0
              exact ⟨0, hu, 0, ⟨0, ValuativeHyperfield.zero_le _, by simp [ha0]⟩,
                by simp⟩
            · obtain ⟨u, hu⟩ := elemSymHyp_nonempty (Fin.tail a) (k + 1)
              have hu_le : u ≤ a 0 * prefixProd (Fin.tail a) k := (hright_bound u hu).trans hp_le
              let target := max u z
              have ht_le : target ≤ a 0 * prefixProd (Fin.tail a) k := max_le hu_le hz
              let w := (a 0)⁻¹ * target
              have ha0_ne : a 0 ≠ 0 := ha0 ▸ ValuativeHyperfield.ofCoe_ne_zero g0
              have ha0_w : a 0 * w = target := mul_inv_cancel_left₀ ha0_ne target
              have hw_le : w ≤ prefixProd (Fin.tail a) k := by
                have h := vf_mul_le_mul_left (a 0)⁻¹ ht_le
                rwa [inv_mul_cancel_left₀ ha0_ne] at h
              refine ⟨u, hu, target, ⟨w, hw_le, ha0_w⟩, ?_⟩
              rcases le_or_gt z u with hzu | huz
              · have htu : target = u := max_eq_left hzu
                rw [htu, ValuativeHyperfield.hadd_self]
                exact hzu
              · have htz : target = z := max_eq_right huz.le
                rw [htz, ValuativeHyperfield.hadd_of_ne huz.ne, max_eq_right huz.le]
                exact Set.mem_singleton _

/-- Corner characterization of `∀ i ∈ [1, n], p.coeff (n - i) ∈ elemSymHyp a i` for antitone
`a : Fin n → ValuativeHyperfield Γ`. -/
theorem forall_mem_elemSymHyp_iff_of_antitone {n : ℕ} {p : HyperPoly (ValuativeHyperfield Γ)}
    {a : Fin n → ValuativeHyperfield Γ} (ha : Antitone a) :
    (∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp a i) ↔
      (∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ≤ prefixProd a i) ∧
      (1 ≤ n → p.coeff 0 = prefixProd a n) ∧
      (∀ (i : ℕ) (hi : i < n), 1 ≤ i → a ⟨i, hi⟩ < a ⟨i - 1, by omega⟩ →
        p.coeff (n - i) = prefixProd a i) := by
  constructor
  · intro hmem
    refine ⟨fun i hi1 hi2 ↦ ?_, fun hn1 ↦ ?_, fun i hi hi1 hjump ↦ ?_⟩
    · have hm := hmem i hi1 hi2
      rw [elemSymHyp_of_antitone ha hi1 hi2] at hm
      split_ifs at hm
      · rw [Set.mem_singleton_iff.mp hm]
      · exact hm
      · rw [Set.mem_singleton_iff.mp hm]
    · have hm := hmem n hn1 le_rfl
      rw [Nat.sub_self, elemSymHyp_self, ← prefixProd_self, Set.mem_singleton_iff] at hm
      exact hm
    · have hm := hmem i hi1 hi.le
      rw [elemSymHyp_of_antitone ha hi1 hi.le] at hm
      split_ifs at hm
      exact Set.mem_singleton_iff.mp hm
  · rintro ⟨hle, htop, hjump⟩ i hi1 hi2
    rw [elemSymHyp_of_antitone ha hi1 hi2]
    split_ifs with hi_lt hj
    · exact Set.mem_singleton_iff.mpr (hjump i hi_lt hi1 hj)
    · exact hle i hi1 hi2
    · have hin : i = n := by omega
      rw [hin, Nat.sub_self]
      exact Set.mem_singleton_iff.mpr (htop (hin ▸ hi1))

/-- Two antitone tuples `a, b : Fin n → ValuativeHyperfield Γ` satisfying the hypersymmetric
conditions for the same polynomial `p` are equal. -/
theorem eq_of_antitone_mem_elemSymHyp {n : ℕ} {p : HyperPoly (ValuativeHyperfield Γ)}
    {a b : Fin n → ValuativeHyperfield Γ} (ha : Antitone a) (hb : Antitone b)
    (hpa : ∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp a i)
    (hpb : ∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp b i) :
    a = b := by
  classical
  by_contra hab
  have hex : ∃ k : ℕ, ∃ hk : k < n, a ⟨k, hk⟩ ≠ b ⟨k, hk⟩ := by
    by_contra hno; push Not at hno
    exact hab (funext fun ⟨k, hk⟩ ↦ hno k hk)
  let k0 := Nat.find hex
  obtain ⟨hk0_lt, hne0⟩ := Nat.find_spec hex
  have heq_lt : ∀ m < k0, (hm : m < n) → a ⟨m, hm⟩ = b ⟨m, hm⟩ := by
    intro m hm hmn
    by_contra hne
    exact Nat.find_min hex hm ⟨hmn, hne⟩
  have hstrict_prod : ∀ {u v : Fin n → ValuativeHyperfield Γ},
      Antitone u → Antitone v →
      (∀ m < k0, (hm : m < n) → u ⟨m, hm⟩ = v ⟨m, hm⟩) →
      v ⟨k0, hk0_lt⟩ < u ⟨k0, hk0_lt⟩ →
      (∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp u i) →
      (∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp v i) → False := by
    intro u v hu hv hpre hlt huv hvv
    rcases (forall_mem_elemSymHyp_iff_of_antitone hu).mp huv with ⟨_, hu_top, hu_jump⟩
    rcases (forall_mem_elemSymHyp_iff_of_antitone hv).mp hvv with ⟨hv_le, _, _⟩
    let S := (Finset.Icc (k0 + 1) n).filter
      (fun i ↦ ∀ (m : ℕ) (hm : m < n), m < i → k0 ≤ m → u ⟨m, hm⟩ = u ⟨k0, hk0_lt⟩)
    have hk1_mem : k0 + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, hk0_lt⟩, fun m hm hmi hmk ↦ ?_⟩
      have hmeq : m = k0 := by omega
      subst hmeq; rfl
    let i := S.max' ⟨k0 + 1, hk1_mem⟩
    have hi_mem : i ∈ S := Finset.max'_mem S ⟨k0 + 1, hk1_mem⟩
    obtain ⟨hi_Icc, hi_const⟩ := Finset.mem_filter.mp hi_mem
    obtain ⟨hi_ge, hi_le⟩ := Finset.mem_Icc.mp hi_Icc
    have hp_eq : p.coeff (n - i) = prefixProd u i := by
      rcases eq_or_lt_of_le hi_le with hi_eq | hi_lt
      · rw [hi_eq, Nat.sub_self]; exact hu_top (by omega)
      · refine hu_jump i hi_lt (by omega) ?_
        have hprev : u ⟨i - 1, by omega⟩ = u ⟨k0, hk0_lt⟩ :=
          hi_const (i - 1) (by omega) (by omega) (by omega)
        rw [hprev]
        have hle_ui : u ⟨i, hi_lt⟩ ≤ u ⟨k0, hk0_lt⟩ := hu (Fin.mk_le_mk.mpr (by omega))
        refine lt_of_le_of_ne hle_ui fun heq ↦ ?_
        have hi1_mem : i + 1 ∈ S := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, hi_lt⟩, fun m hm hmi hmk ↦ ?_⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmi) with rfl | hmlt
          · exact heq
          · exact hi_const m hm hmlt hmk
        exact absurd (Finset.le_max' S (i + 1) hi1_mem) (by omega)
    have hv_bound : p.coeff (n - i) ≤ prefixProd v i := hv_le i (by omega) hi_le
    have hprod_lt : prefixProd v i < prefixProd u i := by
      have hstep : ∀ j : ℕ, k0 + 1 ≤ j → j ≤ i → prefixProd v j < prefixProd u j := by
        intro j hj1 hj2
        induction j with
        | zero => omega
        | succ m ih =>
          have hm_lt : m < n := by omega
          rw [prefixProd_succ v hm_lt, prefixProd_succ u hm_lt]
          have hum_eq : u ⟨m, hm_lt⟩ = u ⟨k0, hk0_lt⟩ := hi_const m hm_lt (by omega) (by omega)
          have hvm_lt : v ⟨m, hm_lt⟩ < u ⟨m, hm_lt⟩ := by
            rw [hum_eq]
            exact (hv (Fin.mk_le_mk.mpr (by omega))).trans_lt hlt
          have hu_ne0 : u ⟨m, hm_lt⟩ ≠ 0 := fun h0 ↦
            absurd (h0 ▸ hvm_lt) (not_lt_of_ge (ValuativeHyperfield.zero_le _))
          rcases eq_or_lt_of_le hj1 with heq | hgt
          · have hmk : m = k0 := by omega
            have hpre_eq : prefixProd v m = prefixProd u m := by
              dsimp [prefixProd]
              congr 1
              apply List.ext_getElem
              · simp
              · intro t ht1 _
                simp only [List.length_take, List.length_ofFn] at ht1
                have htm : t < m := lt_of_lt_of_le ht1 (Nat.min_le_left _ _)
                have htk : t < k0 := hmk ▸ htm
                simp only [List.getElem_take, List.getElem_ofFn]
                exact (hpre t htk (htm.trans hm_lt)).symm
            have hpu_ne0 : prefixProd u m ≠ 0 := by
              refine prefixProd_ne_zero_of_antitone hu hm_lt.le fun _ ↦ ?_
              intro h0
              have hle : u ⟨m, hm_lt⟩ ≤ u ⟨m - 1, by omega⟩ := hu (Fin.mk_le_mk.mpr (by omega))
              exact hu_ne0 (le_antisymm (h0 ▸ hle) (ValuativeHyperfield.zero_le _))
            rw [hpre_eq]
            exact vf_mul_lt_mul_left hpu_ne0 hvm_lt
          · have hih := ih (by omega) (by omega)
            calc prefixProd v m * v ⟨m, hm_lt⟩
                ≤ prefixProd v m * u ⟨m, hm_lt⟩ := vf_mul_le_mul_left _ hvm_lt.le
              _ = u ⟨m, hm_lt⟩ * prefixProd v m := mul_comm _ _
              _ < u ⟨m, hm_lt⟩ * prefixProd u m := vf_mul_lt_mul_left hu_ne0 hih
              _ = prefixProd u m * u ⟨m, hm_lt⟩ := mul_comm _ _
      exact hstep i hi_ge le_rfl
    exact not_lt_of_ge (hp_eq ▸ hv_bound) hprod_lt
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · exact hstrict_prod hb ha (fun m hm hmn ↦ (heq_lt m hm hmn).symm) hlt hpb hpa
  · exact hstrict_prod ha hb heq_lt hgt hpa hpb

/-- Uniqueness up to permutation of valuative root tuples whose elementary hypersymmetric sets
contain the coefficients of `p`. -/
theorem exists_perm_of_mem_elemSymHyp_valuative {n : ℕ}
    {p : HyperPoly (ValuativeHyperfield Γ)} {a b : Fin n → ValuativeHyperfield Γ}
    (hpa : ∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp a i)
    (hpb : ∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp b i) :
    ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ := by
  let σa := Tuple.sortDesc a
  let σb := Tuple.sortDesc b
  have heq : a ∘ σa = b ∘ σb :=
    eq_of_antitone_mem_elemSymHyp (Tuple.antitone_sortDesc a) (Tuple.antitone_sortDesc b)
      (fun i hi1 hi2 ↦ by rw [elemSymHyp_comp_perm]; exact hpa i hi1 hi2)
      (fun i hi1 hi2 ↦ by rw [elemSymHyp_comp_perm]; exact hpb i hi1 hi2)
  refine ⟨σa * σb⁻¹, funext fun j ↦ ?_⟩
  have hj := congrFun heq (σb⁻¹ j)
  simpa [Function.comp_apply] using hj.symm

/-! ### 3. Linear Factor Quotients and Root Multiplicity Formula (Theorem 3.2.4(2)) -/

private lemma succAbove_mk_of_lt {n : ℕ} (l : Fin (n + 1)) {m : ℕ} (hmn : m < n) (hml : m < l.1) :
    l.succAbove ⟨m, hmn⟩ = ⟨m, by omega⟩ :=
  Fin.succAbove_of_castSucc_lt l ⟨m, hmn⟩ (Fin.mk_lt_mk.mpr hml)

private lemma succAbove_mk_of_ge {n : ℕ} (l : Fin (n + 1)) {m : ℕ} (hmn : m < n) (hml : l.1 ≤ m) :
    l.succAbove ⟨m, hmn⟩ = ⟨m + 1, by omega⟩ :=
  Fin.succAbove_of_le_castSucc l ⟨m, hmn⟩ (Fin.mk_le_mk.mpr hml)

private lemma succAbove_mono {n : ℕ} (l : Fin (n + 1)) : Monotone l.succAbove :=
  (Fin.succAboveOrderEmb l).monotone

private lemma prefixProd_succAbove_of_le {n : ℕ} (a : Fin (n + 1) → ValuativeHyperfield Γ)
    (l : Fin (n + 1)) {i : ℕ} (hi : i ≤ l.1) :
    prefixProd (a ∘ l.succAbove) i = prefixProd a i := by
  dsimp [prefixProd]
  congr 1
  apply List.ext_getElem
  · have hl : l.1 ≤ n := Nat.lt_succ_iff.mp l.2
    simp [hi.trans hl, hi.trans (Nat.le_succ_of_le hl)]
  · intro m hm1 _
    simp only [List.length_take, List.length_ofFn] at hm1
    have hml : m < l.1 := lt_of_lt_of_le (lt_of_lt_of_le hm1 (Nat.min_le_left _ _)) hi
    simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
    rw [succAbove_mk_of_lt l (by omega) hml]

private lemma prefixProd_succAbove_of_ge {n : ℕ} (a : Fin (n + 1) → ValuativeHyperfield Γ)
    (l : Fin (n + 1)) {i : ℕ} (hil : l.1 ≤ i) (hin : i ≤ n) :
    prefixProd a (i + 1) = a l * prefixProd (a ∘ l.succAbove) i := by
  induction i, hil using Nat.le_induction with
  | base =>
    rw [prefixProd_succ a l.2, prefixProd_succAbove_of_le a l le_rfl, mul_comm]
  | succ m hml ih =>
    have hm_lt : m < n := by omega
    rw [prefixProd_succ a (by omega : m + 1 < n + 1), ih hm_lt.le,
      prefixProd_succ (a ∘ l.succAbove) hm_lt]
    simp only [Function.comp_apply, succAbove_mk_of_ge l hm_lt hml, mul_assoc]

private lemma exists_index_and_quotient_roots_of_mem_hmul {n : ℕ}
    {p q : HyperPoly (ValuativeHyperfield Γ)} {x : ValuativeHyperfield Γ}
    {a : Fin (n + 1) → ValuativeHyperfield Γ} (ha : Antitone a)
    (hp_deg : p.deg = n + 1) (hp_monic : p.coeff (n + 1) = 1)
    (hpa : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → p.coeff (n + 1 - i) ∈ elemSymHyp a i)
    (hpq : p ∈ (X_sub_C x).hmul q) :
    q.deg = n ∧ q.coeff n = 1 ∧ ∃ l : Fin (n + 1), a l = x ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → q.coeff (n - i) ∈ elemSymHyp (a ∘ l.succAbove) i := by
  rcases (mem_hmul_X_sub_C_iff x p q).mp hpq with ⟨hpq_deg, hp0, hpmid, hptop⟩
  rw [ValuativeHyperfield.neg_eq_self] at hp0
  have hq_deg : q.deg = n := by omega
  have hq_monic : q.coeff n = 1 := by
    rw [← hq_deg, ← hptop, hq_deg, hp_monic]
  rcases (forall_mem_elemSymHyp_iff_of_antitone ha).mp hpa with ⟨hc_le, hc_top, hc_jump⟩
  have hrev_mid : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      p.coeff (n + 1 - i) ∈ HyperAdd.hadd (x * q.coeff (n + 1 - i)) (q.coeff (n - i)) := by
    intro i hi1 hi2
    have hm := hpmid (n + 1 - i) (by omega) (by omega)
    rw [ValuativeHyperfield.neg_eq_self, show n + 1 - i - 1 = n - i by omega] at hm
    exact hm
  by_cases hx0 : x = 0
  · subst hx0
    rw [MulZeroClass.zero_mul] at hp0
    have hprod0 : prefixProd a (n + 1) = 0 := (hc_top (by omega)).symm.trans hp0
    have han0 : a (Fin.last n) = 0 := by
      by_contra hne
      refine prefixProd_ne_zero_of_antitone ha le_rfl (fun _ ↦ hne) hprod0
    have hqd_eq : ∀ i : ℕ, 1 ≤ i → i ≤ n → q.coeff (n - i) = p.coeff (n + 1 - i) := by
      intro i hi1 hi2
      have hm := hrev_mid i hi1 hi2
      rw [MulZeroClass.zero_mul, Polygroup.zero_hadd, Set.mem_singleton_iff] at hm
      exact hm.symm
    let l := Fin.last n
    have ha'_anti : Antitone (a ∘ l.succAbove) := fun _ _ hj ↦
      ha (succAbove_mono l hj)
    refine ⟨hq_deg, hq_monic, l, han0,
      (forall_mem_elemSymHyp_iff_of_antitone ha'_anti).mpr ⟨?_, ?_, ?_⟩⟩
    · intro i hi1 hi2
      rw [hqd_eq i hi1 hi2, prefixProd_succAbove_of_le a l (by simp [l]; omega)]
      exact hc_le i hi1 (by omega)
    · intro hn1
      rw [show (0 : ℕ) = n - n by omega, hqd_eq n hn1 le_rfl, show n + 1 - n = 1 by omega,
        prefixProd_succAbove_of_le a l (by simp [l])]
      by_cases han1 : a ⟨n - 1, by omega⟩ = 0
      · have hp0' : prefixProd a n = 0 := by
          have hstep := prefixProd_succ a (i := n - 1) (by omega)
          rw [Nat.sub_add_cancel hn1, han1, MulZeroClass.mul_zero] at hstep
          exact hstep
        have hle0 : p.coeff 1 ≤ 0 := by
          simpa [hp0', show n + 1 - n = 1 by omega] using hc_le n hn1 (by omega)
        rw [hp0']
        exact le_antisymm hle0 (ValuativeHyperfield.zero_le _)
      · have hpos : 0 < a ⟨n - 1, by omega⟩ :=
          lt_of_le_of_ne (ValuativeHyperfield.zero_le _) (Ne.symm han1)
        have hjump : a ⟨n, Nat.lt_succ_self n⟩ < a ⟨n - 1, by omega⟩ := by
          change a l < a ⟨n - 1, by omega⟩
          rwa [han0]
        simpa [show n + 1 - n = 1 by omega] using hc_jump n (Nat.lt_succ_self n) hn1 hjump
    · intro i hi hi1 hjump
      rw [hqd_eq i hi1 hi.le, prefixProd_succAbove_of_le a l (by simp [l]; omega)]
      have hsa1 : l.succAbove ⟨i, hi⟩ = ⟨i, by omega⟩ :=
        succAbove_mk_of_lt l hi (by simp [l]; omega)
      have hsa2 : l.succAbove ⟨i - 1, by omega⟩ = ⟨i - 1, by omega⟩ :=
        succAbove_mk_of_lt l (m := i - 1) (by omega) (by simp [l]; omega)
      simp only [Function.comp_apply, hsa1, hsa2] at hjump
      exact hc_jump i (by omega) hi1 hjump
  · have hup : ∀ (i : ℕ) (hin : i ≤ n),
        (∀ m : ℕ, (hm : m < i) → x < a ⟨m, by omega⟩) →
        q.coeff (n - i) ≤ prefixProd a i ∧
          (∀ (_ : 1 ≤ i) (hi_lt : i < n + 1), a ⟨i, hi_lt⟩ < a ⟨i - 1, by omega⟩ →
            q.coeff (n - i) = prefixProd a i) := by
      intro i hin hgt_all
      induction i with
      | zero =>
        simp only [Nat.sub_zero, hq_monic, prefixProd_zero, le_rfl, true_and]
        intro h1; omega
      | succ k ih =>
        obtain ⟨hdk_le, _⟩ := ih (by omega) (fun m hm ↦ hgt_all m (by omega))
        have hxk_lt : x < a ⟨k, by omega⟩ := hgt_all k (Nat.lt_succ_self k)
        have hpk_ne : prefixProd a k ≠ 0 := by
          refine prefixProd_ne_zero_of_antitone ha (by omega) fun hk1 ↦ ?_
          have hgt := hgt_all (k - 1) (by omega)
          exact fun h0 ↦ absurd (h0 ▸ hgt) (not_lt_of_ge (ValuativeHyperfield.zero_le _))
        have hxdk_lt : x * q.coeff (n - k) < prefixProd a (k + 1) := by
          calc x * q.coeff (n - k)
              ≤ x * prefixProd a k := vf_mul_le_mul_left x hdk_le
            _ = prefixProd a k * x := mul_comm _ _
            _ < prefixProd a k * a ⟨k, by omega⟩ := vf_mul_lt_mul_left hpk_ne hxk_lt
            _ = prefixProd a (k + 1) := (prefixProd_succ a (by omega)).symm
        have hm := hrev_mid (k + 1) (by omega) hin
        have hsub_nk : n + 1 - (k + 1) = n - k := by omega
        rw [hsub_nk] at hm
        have hck1_le : p.coeff (n - k) ≤ prefixProd a (k + 1) :=
          hsub_nk ▸ hc_le (k + 1) (by omega) (by omega)
        have hdk1_le : q.coeff (n - (k + 1)) ≤ prefixProd a (k + 1) := by
          rw [ValuativeHyperfield.mem_hadd_iff] at hm
          rcases hm with ⟨heq, _⟩ | ⟨_, heq⟩
          · exact heq ▸ hxdk_lt.le
          · rcases le_or_gt (q.coeff (n - (k + 1))) (x * q.coeff (n - k)) with hle | hgt
            · exact hle.trans hxdk_lt.le
            · rw [max_eq_right hgt.le] at heq
              exact heq ▸ hck1_le
        refine ⟨hdk1_le, fun _ hk1_lt hjump ↦ ?_⟩
        have hck1_eq : p.coeff (n - k) = prefixProd a (k + 1) :=
          hsub_nk ▸ hc_jump (k + 1) hk1_lt (by omega) hjump
        rw [hck1_eq, ValuativeHyperfield.mem_hadd_iff] at hm
        rcases hm with ⟨heq, hle⟩ | ⟨_, heq⟩
        · exact absurd (heq ▸ hle) (not_le_of_gt hxdk_lt)
        · rcases le_or_gt (q.coeff (n - (k + 1))) (x * q.coeff (n - k)) with hle | hgt
          · rw [max_eq_left hle] at heq
            exact absurd (heq ▸ le_rfl) (not_le_of_gt hxdk_lt)
          · rw [max_eq_right hgt.le] at heq
            exact heq.symm
    let R : ℕ → ValuativeHyperfield Γ := fun i ↦ x⁻¹ * prefixProd a (i + 1)
    have hdown : ∀ j : ℕ, j ≤ n →
        (∀ m : ℕ, j + 1 ≤ m → (hmn : m < n + 1) → a ⟨m, hmn⟩ < x) →
        ∀ i : ℕ, j ≤ i → i ≤ n →
          q.coeff (n - i) ≤ R i ∧
            (i = n ∨ (∃ hi : i + 1 < n + 1, a ⟨i + 1, hi⟩ < a ⟨i, by omega⟩) →
              q.coeff (n - i) = R i) := by
      intro j hjn hlt_all
      have hmain : ∀ t : ℕ, t ≤ n - j →
          q.coeff t ≤ R (n - t) ∧
            (n - t = n ∨ (∃ hi : n - t + 1 < n + 1, a ⟨n - t + 1, hi⟩ < a ⟨n - t, by omega⟩) →
              q.coeff t = R (n - t)) := by
        intro t ht
        induction t with
        | zero =>
          simp only [Nat.sub_zero, true_or, forall_true_left]
          have hdn : q.coeff 0 = R n := by
            dsimp [R]
            rw [← hc_top (by omega), hp0, inv_mul_cancel_left₀ hx0]
          exact ⟨hdn.le, hdn⟩
        | succ s ih =>
          obtain ⟨hds_le, _⟩ := ih (by omega)
          let idx := n - s
          have hidx_ge : j + 1 ≤ idx := by omega
          have hidx_le : idx ≤ n := by omega
          have ha_idx_lt : a ⟨idx, by omega⟩ < x := hlt_all idx hidx_ge (by omega)
          have hR_rel : R idx = prefixProd a idx * (x⁻¹ * a ⟨idx, by omega⟩) := by
            dsimp [R]
            rw [prefixProd_succ a (by omega), ← mul_assoc, mul_comm x⁻¹, mul_assoc]
          have hxinv_lt_one : x⁻¹ * a ⟨idx, by omega⟩ < 1 := by
            have h := vf_mul_lt_mul_left (inv_ne_zero hx0) ha_idx_lt
            rwa [inv_mul_cancel₀ hx0] at h
          have hR_le : R idx ≤ prefixProd a idx := by
            rw [hR_rel]
            simpa using vf_mul_le_mul_left (prefixProd a idx) hxinv_lt_one.le
          have hm := hrev_mid idx (by omega) hidx_le
          have hs1 : n + 1 - idx = s + 1 := by omega
          have hs0 : n - idx = s := by omega
          rw [hs1, hs0] at hm
          have hc_idx_le : p.coeff (s + 1) ≤ prefixProd a idx :=
            hs1 ▸ hc_le idx (by omega) (by omega)
          have hx_R_prev : x * R (idx - 1) = prefixProd a idx := by
            dsimp [R]
            rw [show idx - 1 + 1 = idx by omega, mul_inv_cancel_left₀ hx0]
          have hxds1_le : x * q.coeff (s + 1) ≤ prefixProd a idx := by
            rw [ValuativeHyperfield.mem_hadd_iff] at hm
            rcases hm with ⟨heq, _⟩ | ⟨_, heq⟩
            · rw [heq]; exact hds_le.trans hR_le
            · rcases le_total (x * q.coeff (s + 1)) (q.coeff s) with hle | hge
              · exact hle.trans (hds_le.trans hR_le)
              · rw [max_eq_left hge] at heq
                exact heq ▸ hc_idx_le
          have hds1_le : q.coeff (s + 1) ≤ R (n - (s + 1)) := by
            have heq_idx : n - (s + 1) = idx - 1 := by dsimp [idx]; omega
            rw [heq_idx]
            have h := vf_mul_le_mul_left x⁻¹ hxds1_le
            rwa [inv_mul_cancel_left₀ hx0, ← hx_R_prev, inv_mul_cancel_left₀ hx0] at h
          refine ⟨hds1_le, fun hcond ↦ ?_⟩
          rcases hcond with hbot | ⟨hi_lt, hjump⟩
          · omega
          · have hjump' : a ⟨idx, by omega⟩ < a ⟨idx - 1, by omega⟩ := by
              have he1 : (⟨n - (s + 1) + 1, hi_lt⟩ : Fin (n + 1)) = ⟨idx, by omega⟩ :=
                Fin.ext (by dsimp [idx]; omega)
              have he2 : (⟨n - (s + 1), by omega⟩ : Fin (n + 1)) = ⟨idx - 1, by omega⟩ :=
                Fin.ext (by dsimp [idx]; omega)
              rwa [he1, he2] at hjump
            have hc_idx_eq : p.coeff (s + 1) = prefixProd a idx := by
              rw [← hs1]; exact hc_jump idx (by omega) (by omega) hjump'
            have hp_idx_ne : prefixProd a idx ≠ 0 := by
              refine prefixProd_ne_zero_of_antitone ha (by omega) fun _ ↦ ?_
              exact fun h0 ↦ absurd (h0 ▸ hjump')
                (not_lt_of_ge (ValuativeHyperfield.zero_le _))
            have hds_lt : q.coeff s < prefixProd a idx := by
              refine hds_le.trans_lt ?_
              rw [hR_rel]
              simpa using vf_mul_lt_mul_left hp_idx_ne hxinv_lt_one
            rw [hc_idx_eq, ValuativeHyperfield.mem_hadd_iff] at hm
            have hx_eq : x * q.coeff (s + 1) = prefixProd a idx := by
              rcases hm with ⟨heq, hle⟩ | ⟨_, heq⟩
              · exact absurd (heq ▸ hle) (not_le_of_gt hds_lt)
              · rcases le_or_gt (q.coeff s) (x * q.coeff (s + 1)) with hle | hgt
                · rw [max_eq_left hle] at heq; exact heq.symm
                · rw [max_eq_right hgt.le] at heq
                  exact absurd (heq ▸ le_rfl) (not_le_of_gt hds_lt)
            rw [show n - (s + 1) = idx - 1 by dsimp [idx]; omega]
            rw [← hx_R_prev] at hx_eq
            have h := congrArg (x⁻¹ * ·) hx_eq
            simpa [inv_mul_cancel_left₀ hx0] using h
      intro i hij hin'
      obtain ⟨ht1, ht2⟩ := hmain (n - i) (by omega)
      have hni : n - (n - i) = i := by omega
      rw [hni] at ht1
      refine ⟨ht1, fun hcond ↦ (ht2 ?_).trans (congrArg R hni)⟩
      rcases hcond with rfl | ⟨hi_lt, hj⟩
      · exact .inl (by omega)
      · refine .inr ⟨by omega, ?_⟩
        have he1 : (⟨n - (n - i) + 1, by omega⟩ : Fin (n + 1)) = ⟨i + 1, hi_lt⟩ :=
          Fin.ext (by dsimp; omega)
        have he2 : (⟨n - (n - i), by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [he1, he2]
    have hex_le : ∃ m : Fin (n + 1), a m ≤ x := by
      by_contra hno; push Not at hno
      obtain ⟨hdn_le, _⟩ := hup n le_rfl (fun m hm ↦ hno ⟨m, by omega⟩)
      have han_gt : x < a (Fin.last n) := hno (Fin.last n)
      have hpn_ne : prefixProd a n ≠ 0 := by
        refine prefixProd_ne_zero_of_antitone ha (Nat.le_succ n) fun hn1 ↦ ?_
        have hgt := hno ⟨n - 1, by omega⟩
        exact fun h0 ↦ absurd (h0 ▸ hgt) (not_lt_of_ge (ValuativeHyperfield.zero_le _))
      have hlt : p.coeff 0 < prefixProd a (n + 1) := by
        calc p.coeff 0
            = x * q.coeff 0 := hp0
          _ ≤ x * prefixProd a n := vf_mul_le_mul_left x (by simpa using hdn_le)
          _ = prefixProd a n * x := mul_comm _ _
          _ < prefixProd a n * a (Fin.last n) := vf_mul_lt_mul_left hpn_ne han_gt
          _ = prefixProd a (n + 1) := (prefixProd_succ a (Nat.lt_succ_self n)).symm
      exact hlt.ne (hc_top (by omega))
    have hex_eq : ∃ l : Fin (n + 1), a l = x := by
      by_contra hno_eq; push Not at hno_eq
      classical
      have hex_lt_idx : ∃ m : ℕ, ∃ hm : m < n + 1, a ⟨m, hm⟩ < x := by
        obtain ⟨m, hm⟩ := hex_le
        exact ⟨m.1, m.2, lt_of_le_of_ne hm (hno_eq m)⟩
      obtain ⟨l0, ⟨hl0_lt, hal0_lt⟩, hl0_min⟩ :
          ∃ l0 : ℕ, (∃ hl0 : l0 < n + 1, a ⟨l0, hl0⟩ < x) ∧
            ∀ m < l0, ¬ ∃ hm : m < n + 1, a ⟨m, hm⟩ < x :=
        ⟨Nat.find hex_lt_idx, Nat.find_spec hex_lt_idx, fun m hm ↦ Nat.find_min hex_lt_idx hm⟩
      have hgt_before : ∀ m < l0, (hm : m < n + 1) → x < a ⟨m, hm⟩ := by
        intro m hm hmn
        have hge : x ≤ a ⟨m, hmn⟩ := not_lt.mp fun hlt ↦ hl0_min m hm ⟨hmn, hlt⟩
        exact lt_of_le_of_ne hge (hno_eq ⟨m, hmn⟩).symm
      have hlt_after : ∀ m : ℕ, l0 + 1 ≤ m → (hmn : m < n + 1) → a ⟨m, hmn⟩ < x :=
        fun m hm hmn ↦ (ha (Fin.mk_le_mk.mpr (by omega))).trans_lt hal0_lt
      rcases eq_or_ne l0 0 with rfl | hl0_ne
      · obtain ⟨hd0_le, _⟩ :=
          hdown 0 (Nat.zero_le n) hlt_after 0 le_rfl (Nat.zero_le n)
        rw [Nat.sub_zero, hq_monic] at hd0_le
        have hR0_lt : R 0 < 1 := by
          dsimp [R]
          rw [prefixProd_succ a (Nat.zero_lt_succ n), prefixProd_zero, one_mul]
          have h := vf_mul_lt_mul_left (inv_ne_zero hx0) hal0_lt
          rwa [inv_mul_cancel₀ hx0] at h
        exact absurd hd0_le (not_le_of_gt hR0_lt)
      · have hl0_le_n : l0 ≤ n := by omega
        obtain ⟨hdl_prev, _⟩ := hup (l0 - 1) (by omega)
          (fun m hm ↦ hgt_before m (by omega) (by omega))
        obtain ⟨hdl_cur, _⟩ := hdown l0 hl0_le_n hlt_after l0 le_rfl hl0_le_n
        have hal_prev_gt : x < a ⟨l0 - 1, by omega⟩ := hgt_before (l0 - 1) (by omega) (by omega)
        have hjump_l0 : a ⟨l0, hl0_lt⟩ < a ⟨l0 - 1, by omega⟩ := hal0_lt.trans hal_prev_gt
        have hcl0_eq : p.coeff (n + 1 - l0) = prefixProd a l0 :=
          hc_jump l0 hl0_lt (Nat.pos_of_ne_zero hl0_ne) hjump_l0
        have hpl_prev_ne : prefixProd a (l0 - 1) ≠ 0 := by
          refine prefixProd_ne_zero_of_antitone ha (by omega) fun _ ↦ ?_
          have hgt := hgt_before (l0 - 2) (by omega) (by omega)
          exact fun h0 ↦ absurd (h0 ▸ hgt) (not_lt_of_ge (ValuativeHyperfield.zero_le _))
        have hx_prev_lt : x * q.coeff (n + 1 - l0) < prefixProd a l0 := by
          rw [show n + 1 - l0 = n - (l0 - 1) by omega]
          calc x * q.coeff (n - (l0 - 1))
              ≤ x * prefixProd a (l0 - 1) := vf_mul_le_mul_left x hdl_prev
            _ = prefixProd a (l0 - 1) * x := mul_comm _ _
            _ < prefixProd a (l0 - 1) * a ⟨l0 - 1, by omega⟩ :=
                vf_mul_lt_mul_left hpl_prev_ne hal_prev_gt
            _ = prefixProd a l0 := by
                simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0_ne)] using
                  (prefixProd_succ a (i := l0 - 1) (by omega)).symm
        have hpl0_ne : prefixProd a l0 ≠ 0 := by
          have hstep := prefixProd_succ a (i := l0 - 1) (by omega)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0_ne)] at hstep
          rw [hstep]
          exact mul_ne_zero hpl_prev_ne fun h0 ↦
            absurd (h0 ▸ hal_prev_gt) (not_lt_of_ge (ValuativeHyperfield.zero_le _))
        have hRl0_lt : R l0 < prefixProd a l0 := by
          dsimp [R]
          rw [prefixProd_succ a hl0_lt, ← mul_assoc, mul_comm x⁻¹, mul_assoc]
          have hxinv : x⁻¹ * a ⟨l0, hl0_lt⟩ < 1 := by
            have h := vf_mul_lt_mul_left (inv_ne_zero hx0) hal0_lt
            rwa [inv_mul_cancel₀ hx0] at h
          simpa using vf_mul_lt_mul_left hpl0_ne hxinv
        have hdl0_lt : q.coeff (n - l0) < prefixProd a l0 := hdl_cur.trans_lt hRl0_lt
        have hm := hrev_mid l0 (Nat.pos_of_ne_zero hl0_ne) hl0_le_n
        rw [hcl0_eq, ValuativeHyperfield.mem_hadd_iff] at hm
        rcases hm with ⟨_, hle⟩ | ⟨_, heq⟩
        · exact absurd hle (not_le_of_gt hx_prev_lt)
        · exact absurd (heq ▸ le_rfl) (not_le_of_gt (max_lt hx_prev_lt hdl0_lt))
    classical
    have hex_nat : ∃ m : ℕ, ∃ hm : m < n + 1, a ⟨m, hm⟩ = x := by
      obtain ⟨l, hl⟩ := hex_eq; exact ⟨l.1, l.2, hl⟩
    obtain ⟨l0, ⟨hl0_lt, hal0_eq⟩, hl0_min⟩ :
        ∃ l0 : ℕ, (∃ hl0 : l0 < n + 1, a ⟨l0, hl0⟩ = x) ∧
          ∀ m < l0, ¬ ∃ hm : m < n + 1, a ⟨m, hm⟩ = x :=
      ⟨Nat.find hex_nat, Nat.find_spec hex_nat, fun m hm ↦ Nat.find_min hex_nat hm⟩
    let l : Fin (n + 1) := ⟨l0, hl0_lt⟩
    have hgt_before : ∀ m < l0, (hm : m < n + 1) → x < a ⟨m, hm⟩ := by
      intro m hm hmn
      exact lt_of_le_of_ne (hal0_eq.symm.trans_le (ha (Fin.mk_le_mk.mpr hm.le)))
        fun heq ↦ hl0_min m hm ⟨hmn, heq.symm⟩
    have ha'_anti : Antitone (a ∘ l.succAbove) := fun _ _ hj ↦
      ha (succAbove_mono l hj)
    have hR_eq_Q : ∀ i : ℕ, l0 ≤ i → i ≤ n → R i = prefixProd (a ∘ l.succAbove) i := by
      intro i hil hin
      dsimp [R]
      rw [prefixProd_succAbove_of_ge a l hil hin, show a l = x from hal0_eq,
        inv_mul_cancel_left₀ hx0]
    have hle_Q : ∀ i : ℕ, 1 ≤ i → i ≤ n → q.coeff (n - i) ≤ prefixProd (a ∘ l.succAbove) i := by
      intro i hi1 hi2
      by_cases hil : i ≤ l0
      · rw [prefixProd_succAbove_of_le a l hil]
        exact (hup i hi2 (fun m hm ↦ hgt_before m (hm.trans_le hil) (by omega))).1
      · push Not at hil
        have hstep : ∀ m : ℕ, l0 ≤ m → m ≤ n →
            q.coeff (n - m) ≤ prefixProd (a ∘ l.succAbove) m := by
          intro m hml hmn
          induction m, hml using Nat.le_induction with
          | base =>
            rw [prefixProd_succAbove_of_le a l le_rfl]
            exact (hup l0 hmn (fun k hk ↦ hgt_before k hk (by omega))).1
          | succ k hkl ih =>
            have hk_le : q.coeff (n - k) ≤ prefixProd (a ∘ l.succAbove) k := ih (by omega)
            have hm := hrev_mid (k + 1) (by omega) hmn
            rw [show n + 1 - (k + 1) = n - k by omega] at hm
            have hx_le : x * q.coeff (n - k) ≤ prefixProd a (k + 1) := by
              rw [prefixProd_succAbove_of_ge a l hkl (by omega),
                show a l = x from hal0_eq]
              exact vf_mul_le_mul_left x hk_le
            have hc_le' : p.coeff (n - k) ≤ prefixProd a (k + 1) := by
              simpa [show n + 1 - (k + 1) = n - k by omega] using
                hc_le (k + 1) (by omega) (by omega)
            by_cases hak1 : a ⟨k + 1, by omega⟩ = x
            · have hQ_eq : prefixProd (a ∘ l.succAbove) (k + 1) = prefixProd a (k + 1) := by
                rw [prefixProd_succ (a ∘ l.succAbove) (by omega)]
                have hsa : l.succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ :=
                  succAbove_mk_of_ge l (m := k) (by omega) hkl
                simp only [Function.comp_apply, hsa, hak1]
                rw [prefixProd_succAbove_of_ge a l hkl (by omega),
                  show a l = x from hal0_eq, mul_comm]
              rw [hQ_eq]
              rw [ValuativeHyperfield.mem_hadd_iff] at hm
              rcases hm with ⟨heq, _⟩ | ⟨_, heq⟩
              · exact heq ▸ hx_le
              · rcases le_or_gt (q.coeff (n - (k + 1))) (x * q.coeff (n - k)) with hle | hgt
                · exact hle.trans hx_le
                · rw [max_eq_right hgt.le] at heq
                  exact heq ▸ hc_le'
            · have hak1_lt : a ⟨k + 1, by omega⟩ < x :=
                lt_of_le_of_ne ((ha (Fin.mk_le_mk.mpr (by omega))).trans_eq hal0_eq) hak1
              have hlt_tail : ∀ t : ℕ, k + 1 ≤ t → (ht : t < n + 1) → a ⟨t, ht⟩ < x :=
                fun t ht htn ↦ (ha (Fin.mk_le_mk.mpr ht)).trans_lt hak1_lt
              rw [← hR_eq_Q (k + 1) (by omega) hmn]
              exact (hdown (k + 1) hmn
                (fun t ht htn ↦ hlt_tail t (by omega) htn) (k + 1) le_rfl hmn).1
        exact hstep i hil.le hi2
    refine ⟨hq_deg, hq_monic, l, hal0_eq,
      (forall_mem_elemSymHyp_iff_of_antitone ha'_anti).mpr ⟨hle_Q, ?_, ?_⟩⟩
    · intro hn1
      have hdn : q.coeff 0 = R n := by
        dsimp [R]; rw [← hc_top (by omega), hp0, inv_mul_cancel_left₀ hx0]
      rw [hdn, hR_eq_Q n (by omega) le_rfl]
    · intro i hi hi1 hjump
      by_cases hil : i ≤ l0
      · rw [prefixProd_succAbove_of_le a l hil]
        have hj_orig : a ⟨i, by omega⟩ < a ⟨i - 1, by omega⟩ := by
          rcases eq_or_lt_of_le hil with rfl | hlt_il
          · rw [show a ⟨i, by omega⟩ = x from hal0_eq]
            exact hgt_before (i - 1) (by omega) (by omega)
          · have hsa1 : l.succAbove ⟨i, hi⟩ = ⟨i, by omega⟩ :=
              succAbove_mk_of_lt l hi hlt_il
            have hsa2 : l.succAbove ⟨i - 1, by omega⟩ = ⟨i - 1, by omega⟩ :=
              succAbove_mk_of_lt l (m := i - 1) (by omega) (by dsimp [l]; omega)
            simpa only [Function.comp_apply, hsa1, hsa2] using hjump
        exact (hup i hi.le (fun m hm ↦ hgt_before m (hm.trans_le hil) (by omega))).2
          hi1 (by omega) hj_orig
      · push Not at hil
        have hsa1 : l.succAbove ⟨i, hi⟩ = ⟨i + 1, by omega⟩ :=
          succAbove_mk_of_ge l (m := i) hi hil.le
        have hsa2 : l.succAbove ⟨i - 1, by omega⟩ = ⟨i, by omega⟩ :=
          (succAbove_mk_of_ge l (m := i - 1) (by omega) (by dsimp [l]; omega)).trans
            (Fin.ext (Nat.sub_add_cancel hi1))
        simp only [Function.comp_apply, hsa1, hsa2] at hjump
        have hai1_lt_x : a ⟨i + 1, by omega⟩ < x :=
          hjump.trans_le ((ha (Fin.mk_le_mk.mpr hil.le)).trans_eq hal0_eq)
        have hlt_tail : ∀ m : ℕ, i + 1 ≤ m → (hmn : m < n + 1) → a ⟨m, hmn⟩ < x :=
          fun m hm hmn ↦ (ha (Fin.mk_le_mk.mpr hm)).trans_lt hai1_lt_x
        rw [← hR_eq_Q i hil.le hi.le]
        exact (hdown i hi.le hlt_tail i le_rfl hi.le).2 (.inr ⟨by omega, hjump⟩)

private lemma haddList_le_of_forall_le {l : List (ValuativeHyperfield Γ)}
    {M : ValuativeHyperfield Γ} (hl : ∀ u ∈ l, u ≤ M) :
    ∀ z ∈ haddList l, z ≤ M := by
  induction l with
  | nil =>
    intro z hz; rw [haddList_nil, Set.mem_singleton_iff] at hz
    exact hz ▸ ValuativeHyperfield.zero_le M
  | cons u us ih =>
    intro z hz
    rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hz
    rcases hz with ⟨w, hw, hzw⟩
    have hu : u ≤ M := hl u List.mem_cons_self
    have hwM : w ≤ M := ih (fun v hv ↦ hl v (List.mem_cons_of_mem u hv)) w hw
    rw [ValuativeHyperfield.mem_hadd_iff] at hzw
    rcases hzw with ⟨rfl, hzu⟩ | ⟨_, rfl⟩
    · exact hzu.trans hu
    · exact max_le hu hwM

private lemma zero_mem_eval_of_antitone_mem_range {n : ℕ}
    {p : HyperPoly (ValuativeHyperfield Γ)} {x : ValuativeHyperfield Γ}
    {a : Fin (n + 1) → ValuativeHyperfield Γ} (ha : Antitone a)
    (hp_deg : p.deg = n + 1) (hp_monic : p.coeff (n + 1) = 1)
    (hpa : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → p.coeff (n + 1 - i) ∈ elemSymHyp a i)
    (hx_mem : x ∈ Set.range a) :
    (0 : ValuativeHyperfield Γ) ∈ p.eval x := by
  rcases (forall_mem_elemSymHyp_iff_of_antitone ha).mp hpa with ⟨hc_le, hc_top, hc_jump⟩
  by_cases hx0 : x = 0
  · subst hx0
    rcases hx_mem with ⟨k, hk⟩
    have han0 : a (Fin.last n) = 0 :=
      le_antisymm (hk ▸ ha (Fin.le_last k)) (ValuativeHyperfield.zero_le _)
    have hp0 : p.coeff 0 = 0 := by
      rw [hc_top (by omega), prefixProd_succ a (Nat.lt_succ_self n),
        show a ⟨n, Nat.lt_succ_self n⟩ = a (Fin.last n) from rfl, han0, MulZeroClass.mul_zero]
    rw [eval_zero, hp0]
    exact Set.mem_singleton 0
  · classical
    have hex_nat : ∃ m : ℕ, ∃ hm : m < n + 1, a ⟨m, hm⟩ = x := by
      rcases hx_mem with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩
    let l := Nat.find hex_nat
    obtain ⟨hl_lt, hal_eq⟩ := Nat.find_spec hex_nat
    have hgt_before : ∀ m < l, (hm : m < n + 1) → x < a ⟨m, hm⟩ := by
      intro m hm hmn
      have hge : x ≤ a ⟨m, hmn⟩ := hal_eq ▸ ha (Fin.mk_le_mk.mpr hm.le)
      exact lt_of_le_of_ne hge fun heq ↦ Nat.find_min hex_nat hm ⟨hmn, heq.symm⟩
    let S := (Finset.Icc (l + 1) (n + 1)).filter
      (fun r ↦ ∀ (m : ℕ) (hm : m < n + 1), m < r → l ≤ m → a ⟨m, hm⟩ = x)
    have hl1_mem : l + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, hl_lt⟩, fun m hm hmr hml ↦ ?_⟩
      have hmeq : m = l := by omega
      subst hmeq; exact hal_eq
    let r := S.max' ⟨l + 1, hl1_mem⟩
    have hr_mem : r ∈ S := Finset.max'_mem S ⟨l + 1, hl1_mem⟩
    obtain ⟨hr_Icc, hr_const⟩ := Finset.mem_filter.mp hr_mem
    obtain ⟨hr_ge, hr_le⟩ := Finset.mem_Icc.mp hr_Icc
    let term : ℕ → ValuativeHyperfield Γ := fun k ↦ p.coeff k * x ^ k
    let M : ValuativeHyperfield Γ := prefixProd a l * x ^ (n + 1 - l)
    have hstep_ge : ∀ m : ℕ, l + 1 ≤ m → m ≤ n + 1 → prefixProd a m * x ^ (n + 1 - m) ≤ M := by
      intro m hml hmn
      induction m, hml using Nat.le_induction with
      | base =>
        have h1 : prefixProd a (l + 1) = prefixProd a l * x := by
          rw [prefixProd_succ a hl_lt, hal_eq]
        have h2 : n + 1 - l = (n + 1 - (l + 1)) + 1 := by omega
        dsimp [M]
        rw [h1, h2, pow_succ, mul_assoc, mul_comm x (x ^ (n + 1 - (l + 1)))]
      | succ t htl ih =>
        have ht_lt : t < n + 1 := by omega
        have hat_le : a ⟨t, ht_lt⟩ ≤ x := hal_eq ▸ ha (Fin.mk_le_mk.mpr (by omega))
        have h2 : n + 1 - t = (n + 1 - (t + 1)) + 1 := by omega
        calc prefixProd a (t + 1) * x ^ (n + 1 - (t + 1))
            = (prefixProd a t * a ⟨t, ht_lt⟩) * x ^ (n + 1 - (t + 1)) := by
              rw [prefixProd_succ a ht_lt]
          _ ≤ (prefixProd a t * x) * x ^ (n + 1 - (t + 1)) :=
              vf_mul_le_mul (vf_mul_le_mul_left _ hat_le) le_rfl
          _ = prefixProd a t * x ^ (n + 1 - t) := by
              rw [h2, pow_succ, mul_assoc, mul_comm x (x ^ (n + 1 - (t + 1)))]
          _ ≤ M := ih (by omega)
    have hP_step : ∀ i : ℕ, i ≤ n + 1 → prefixProd a i * x ^ (n + 1 - i) ≤ M := by
      intro i hi
      by_cases hil : i ≤ l
      · have hdown_l : ∀ t : ℕ, t ≤ l → prefixProd a (l - t) * x ^ (n + 1 - (l - t)) ≤ M := by
          intro t ht
          induction t with
          | zero => simp [M]
          | succ s ih =>
            let idx := l - (s + 1)
            have hidx_lt : idx < l := by omega
            have h1 : l - s = idx + 1 := by omega
            have h2 : n + 1 - idx = (n + 1 - (idx + 1)) + 1 := by omega
            calc prefixProd a idx * x ^ (n + 1 - idx)
                = prefixProd a idx * (x ^ (n + 1 - (idx + 1)) * x) := by rw [h2, pow_succ]
              _ = (prefixProd a idx * x) * x ^ (n + 1 - (idx + 1)) := by
                  rw [mul_assoc, mul_comm (x ^ (n + 1 - (idx + 1))) x]
              _ ≤ (prefixProd a idx * a ⟨idx, by omega⟩) * x ^ (n + 1 - (idx + 1)) :=
                  vf_mul_le_mul (vf_mul_le_mul_left _ (hgt_before idx hidx_lt (by omega)).le) le_rfl
              _ = prefixProd a (l - s) * x ^ (n + 1 - (l - s)) := by
                  rw [h1, prefixProd_succ a (by omega)]
              _ ≤ M := ih (by omega)
        simpa [show l - (l - i) = i by omega] using hdown_l (l - i) (by omega)
      · push Not at hil
        exact hstep_ge i hil hi
    have hterm_le : ∀ k ≤ n + 1, term k ≤ M := by
      intro k hk
      dsimp [term]
      rcases eq_or_lt_of_le hk with rfl | hk_lt
      · rw [hp_monic, one_mul]
        simpa using hP_step 0 (Nat.zero_le _)
      · let i := n + 1 - k
        have hk_eq : k = n + 1 - i := by omega
        rw [hk_eq]
        exact (vf_mul_le_mul (hc_le i (by omega) (by omega)) le_rfl).trans (hP_step i (by omega))
    have hterm_l : term (n + 1 - l) = M := by
      dsimp [term, M]
      rcases eq_or_ne l 0 with hl0 | hl0
      · simp [hl0, hp_monic]
      · rw [hc_jump l hl_lt (Nat.pos_of_ne_zero hl0)]
        rw [hal_eq]
        exact hgt_before (l - 1) (by omega) (by omega)
    have hPr_eq : prefixProd a r * x ^ (n + 1 - r) = M := by
      have hstep_eq : ∀ m : ℕ, l ≤ m → m ≤ r → prefixProd a m * x ^ (n + 1 - m) = M := by
        intro m hml hmr
        induction m, hml using Nat.le_induction with
        | base => rfl
        | succ t htl ih =>
          have ht_eq : a ⟨t, by omega⟩ = x := hr_const t (by omega) (by omega) htl
          have h2 : n + 1 - t = (n + 1 - (t + 1)) + 1 := by omega
          rw [prefixProd_succ a (by omega), ht_eq, ← ih (by omega), h2, pow_succ, mul_assoc,
            mul_comm x (x ^ (n + 1 - (t + 1)))]
      exact hstep_eq r (by omega) le_rfl
    have hterm_r : term (n + 1 - r) = M := by
      dsimp [term]
      rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
      · rw [hr_eq, Nat.sub_self, pow_zero, mul_one, hc_top (by omega), ← hPr_eq, hr_eq,
          Nat.sub_self, pow_zero, mul_one]
      · have hjump_r : a ⟨r, hr_lt⟩ < a ⟨r - 1, by omega⟩ := by
          have hprev : a ⟨r - 1, by omega⟩ = x := hr_const (r - 1) (by omega) (by omega) (by omega)
          rw [hprev]
          have hle_ar : a ⟨r, hr_lt⟩ ≤ x := hal_eq ▸ ha (Fin.mk_le_mk.mpr (by omega))
          refine lt_of_le_of_ne hle_ar fun heq ↦ ?_
          have hr1_mem : r + 1 ∈ S := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, hr_lt⟩, fun m hm hmr hml ↦ ?_⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmr) with rfl | hmlt
            · exact heq
            · exact hr_const m hm hmlt hml
          exact absurd (Finset.le_max' S (r + 1) hr1_mem) (by omega)
        rw [hc_jump r hr_lt (by omega) hjump_r, hPr_eq]
    rw [eval_eq_haddList_range, hp_deg]
    let k1 := n + 1 - r
    let k2 := n + 1 - l
    have hk_ne : k1 ≠ k2 := by omega
    have hk1_mem : k1 ∈ List.range (n + 2) := List.mem_range.mpr (by omega)
    have hp1 : (List.range (n + 2)).Perm (k1 :: (List.range (n + 2)).erase k1) :=
      List.perm_cons_erase hk1_mem
    have hk2_mem : k2 ∈ (List.range (n + 2)).erase k1 :=
      (List.nodup_range.mem_erase_iff).mpr ⟨hk_ne.symm, List.mem_range.mpr (by omega)⟩
    have hp2 : ((List.range (n + 2)).erase k1).Perm
        (k2 :: ((List.range (n + 2)).erase k1).erase k2) :=
      List.perm_cons_erase hk2_mem
    let restIdx := ((List.range (n + 2)).erase k1).erase k2
    have hperm_idx : (List.range (n + 2)).Perm ([k1, k2] ++ restIdx) :=
      hp1.trans (List.Perm.cons k1 hp2)
    have hperm_map : ((List.range (n + 2)).map term).Perm
        ([term k1, term k2] ++ restIdx.map term) := by
      simpa using hperm_idx.map term
    change (0 : ValuativeHyperfield Γ) ∈ haddList ((List.range (n + 2)).map term)
    rw [haddList_perm hperm_map, haddList_append, hterm_r, hterm_l,
      haddList_cons_cons, haddList_singleton, haddLeft_singleton, ValuativeHyperfield.hadd_self]
    obtain ⟨w, hw⟩ := haddList_nonempty (restIdx.map term)
    have hw_le : w ≤ M := by
      refine haddList_le_of_forall_le (fun u hu ↦ ?_) w hw
      rcases List.mem_map.mp hu with ⟨k, hk, rfl⟩
      have hk_range : k ∈ List.range (n + 2) :=
        List.mem_of_mem_erase (List.mem_of_mem_erase hk)
      exact hterm_le k (Nat.lt_succ_iff.mp (List.mem_range.mp hk_range))
    exact mem_haddSet_iff.mpr ⟨w, hw_le, w, hw,
      by rw [ValuativeHyperfield.hadd_self]; exact ValuativeHyperfield.zero_le w⟩

/-- Over any `ValuativeHyperfield Γ`, if a monic polynomial `p` of degree `n` satisfies
`∀ i ∈ [1, n], p.coeff (n - i) ∈ elemSymHyp a i`, then for every `x : ValuativeHyperfield Γ`,
`mult x p = #{j : Fin n | a j = x}`. -/
theorem mult_eq_card_of_mem_elemSymHyp_valuative {n : ℕ}
    {p : HyperPoly (ValuativeHyperfield Γ)} {a : Fin n → ValuativeHyperfield Γ}
    (hp_deg : p.deg = n) (hp_monic : p.coeff n = 1)
    (hpa : ∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp a i)
    (x : ValuativeHyperfield Γ) :
    mult x p = (Finset.univ.filter (fun j : Fin n ↦ a j = x)).card := by
  have hcard_perm : ∀ {m : ℕ} (b : Fin m → ValuativeHyperfield Γ) (σ : Equiv.Perm (Fin m)),
      (Finset.univ.filter (fun j : Fin m ↦ b (σ j) = x)).card =
        (Finset.univ.filter (fun j : Fin m ↦ b j = x)).card := by
    intro m b σ
    exact Finset.card_bij (fun j _ ↦ σ j) (by simp) (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)
  suffices hanti : ∀ (m : ℕ) (q : HyperPoly (ValuativeHyperfield Γ))
      (b : Fin m → ValuativeHyperfield Γ),
      Antitone b → q.deg = m → q.coeff m = 1 →
      (∀ i : ℕ, 1 ≤ i → i ≤ m → q.coeff (m - i) ∈ elemSymHyp b i) →
      mult x q = (Finset.univ.filter (fun j : Fin m ↦ b j = x)).card by
    let σ := Tuple.sortDesc a
    have hm := hanti n p (a ∘ σ) (Tuple.antitone_sortDesc a) hp_deg hp_monic
      (fun i hi1 hi2 ↦ by rw [elemSymHyp_comp_perm]; exact hpa i hi1 hi2)
    exact hm.trans (hcard_perm a σ)
  intro m
  induction m with
  | zero =>
    intro q b _ hq_deg _ _
    have hle := mult_le_deg x q
    rw [hq_deg] at hle
    simp [Nat.eq_zero_of_le_zero hle]
  | succ m ih =>
    intro q b hb hq_deg hq_monic hqb
    have hcard_succAbove : ∀ l : Fin (m + 1), b l = x →
        1 + (Finset.univ.filter (fun j : Fin m ↦ b (l.succAbove j) = x)).card =
          (Finset.univ.filter (fun j : Fin (m + 1) ↦ b j = x)).card := by
      intro l hbl
      have hl_mem : l ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ b j = x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hbl⟩
      rw [← Finset.card_erase_add_one hl_mem, add_comm]
      congr 1
      refine Finset.card_bij (fun j _ ↦ l.succAbove j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨l.succAbove_ne j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact l.succAbove_right_injective h
      · intro k hk
        obtain ⟨hk_ne, hk_filt⟩ := Finset.mem_erase.mp hk
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk_ne
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hk_filt).2⟩, rfl⟩
    by_cases hx_mem : x ∈ Set.range b
    · have hroot : (0 : ValuativeHyperfield Γ) ∈ q.eval x :=
        zero_mem_eval_of_antitone_mem_range hb hq_deg hq_monic hqb hx_mem
      obtain ⟨r, hqr, hmult_eq⟩ := exists_hmul_mult_eq hroot
      obtain ⟨hr_deg, hr_monic, l, hbl, hrb⟩ :=
        exists_index_and_quotient_roots_of_mem_hmul hb hq_deg hq_monic hqb hqr
      have hb'_anti : Antitone (b ∘ l.succAbove) := fun _ _ hj ↦
        hb (succAbove_mono l hj)
      rw [hmult_eq, ih r (b ∘ l.succAbove) hb'_anti hr_deg hr_monic hrb]
      exact hcard_succAbove l hbl
    · have hnot_root : (0 : ValuativeHyperfield Γ) ∉ q.eval x := by
        intro hroot
        obtain ⟨r, hqr⟩ := (zero_mem_eval_iff_exists_hmul q x).mp hroot
        obtain ⟨_, _, l, hbl, _⟩ :=
          exists_index_and_quotient_roots_of_mem_hmul hb hq_deg hq_monic hqb hqr
        exact hx_mem ⟨l, hbl⟩
      rw [mult_eq_zero_of_not_mem_eval hnot_root]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hbj
      exact hx_mem ⟨j, hbj⟩

end ValuativeOrder

end HyperPoly

end Papers.arxiv_2010_09492
