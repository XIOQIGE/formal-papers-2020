module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Gates, Robert Kelvey, "Relator
   Games on Groups", arXiv:2011.08915v2, https://arxiv.org/abs/2011.08915v2, DOI:
   https://doi.org/10.5281/zenodo.10939703. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2011_08915.Games

/-!
# Dihedral Generating Sets and Coxeter Isomorphism

Formalizes the dihedral generating sets (`coxeterGenSet` and `dihedralGenSet`), symmetry
automorphism (`flipRot`), and the Coxeter Cayley graph isomorphism with `Z_{2n}` from Section 3 of
Zachary Gates and Robert Kelvey, *Relator Games on Groups* (`arXiv:2011.08915v2`).

## Main declarations

* `Papers.arxiv_2011_08915.coxeterGenSet`, `Papers.arxiv_2011_08915.coxeterCayleyIso`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_coxeter`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_coxeter`: isomorphism between the Coxeter
  Cayley graph of $D_n$ and the cyclic graph on $\mathbb{Z}_{2n}$, giving Player 2's win in
  $\mathrm{REL}$ and Player 1's win in $\mathrm{RAV}$.
* `Papers.arxiv_2011_08915.dihedralGenSet`, `Papers.arxiv_2011_08915.flipRot`:
  canonical rotation-reflection generating set $\{r, s\}$ and reflection-fixing automorphism.

## Source correspondence

* Example 3.1 (`RelatorGames.tex:262-268`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Generating Sets and Dihedral Symmetry -/

section GeneratingSets

lemma natCast_zmod_injOn {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a : ZMod n) = (b : ZMod n) ↔ a = b := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv
  · rintro rfl
    rfl

/-- The Coxeter generating set `{sr 0, sr 1}` of `DihedralGroup n`. -/
def coxeterGenSet (n : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.sr 0, DihedralGroup.sr 1}

lemma coxeterGenSet_def (n : ℕ) :
    coxeterGenSet n = {DihedralGroup.sr 0, DihedralGroup.sr 1} := rfl

@[simp, grind =]
lemma mem_coxeterGenSet {n : ℕ} {x : DihedralGroup n} :
    x ∈ coxeterGenSet n ↔ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 1 := Iff.rfl

lemma one_not_mem_coxeterGenSet (n : ℕ) : (1 : DihedralGroup n) ∉ coxeterGenSet n := by
  rintro (h | h) <;> rw [DihedralGroup.one_def] at h <;> cases h

lemma closure_coxeterGenSet_eq_top (n : ℕ) :
    Subgroup.closure (coxeterGenSet n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hs0 : DihedralGroup.sr (0 : ZMod n) ∈ Subgroup.closure (coxeterGenSet n) :=
    Subgroup.subset_closure (by simp)
  have hs1 : DihedralGroup.sr (1 : ZMod n) ∈ Subgroup.closure (coxeterGenSet n) :=
    Subgroup.subset_closure (by simp)
  have hr1 : DihedralGroup.r (1 : ZMod n) ∈ Subgroup.closure (coxeterGenSet n) := by
    simpa using Subgroup.mul_mem _ hs0 hs1
  rcases eq_or_ne n 0 with rfl | hn0
  · have hz : ∀ k : ℤ, DihedralGroup.r (k : ZMod 0) ∈ Subgroup.closure (coxeterGenSet 0) := by
      intro k
      simpa [DihedralGroup.r_one_zpow] using Subgroup.zpow_mem _ hr1 k
    rcases x with k | k
    · exact hz k
    · have hk : DihedralGroup.r (-k : ℤ) ∈ Subgroup.closure (coxeterGenSet 0) := hz (-k)
      simpa using Subgroup.mul_mem _ hk hs0
  · have : NeZero n := ⟨hn0⟩
    have hn : ∀ k : ZMod n, DihedralGroup.r k ∈ Subgroup.closure (coxeterGenSet n) := by
      intro k
      rw [← ZMod.natCast_zmod_val k, ← DihedralGroup.r_one_pow]
      exact Subgroup.pow_mem _ hr1 k.val
    rcases x with k | k
    · exact hn k
    · simpa using Subgroup.mul_mem _ (hn (-k)) hs0

/-- The canonical rotation-reflection generating set `{r 1, sr 0}` of `DihedralGroup n`. -/
def dihedralGenSet (n : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.r 1, DihedralGroup.sr 0}

lemma dihedralGenSet_def (n : ℕ) :
    dihedralGenSet n = {DihedralGroup.r 1, DihedralGroup.sr 0} := rfl

@[simp, grind =]
lemma mem_dihedralGenSet {n : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralGenSet n ↔ x = DihedralGroup.r 1 ∨ x = DihedralGroup.sr 0 := Iff.rfl

lemma one_not_mem_dihedralGenSet {n : ℕ} (hn : 2 ≤ n) :
    (1 : DihedralGroup n) ∉ dihedralGenSet n := by
  simp only [mem_dihedralGenSet, DihedralGroup.one_def, DihedralGroup.r.injEq, reduceCtorEq,
    or_false]
  intro h
  have hv : ((0 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using h
  rw [natCast_zmod_injOn (by omega) (by omega)] at hv
  omega

@[grind =]
lemma mem_symmGenSet_dihedralGenSet {n : ℕ} {x : DihedralGroup n} :
    x ∈ symmGenSet (dihedralGenSet n) ↔
      x = DihedralGroup.r 1 ∨ x = DihedralGroup.r (-1) ∨ x = DihedralGroup.sr 0 := by
  simp only [mem_symmGenSet, mem_dihedralGenSet]
  constructor
  · rintro ((rfl | rfl) | (h | h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by rw [← inv_inv x, h, DihedralGroup.inv_r]))
    · exact Or.inr (Or.inr (by rw [← inv_inv x, h, DihedralGroup.inv_sr]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (Or.inr rfl)

lemma closure_dihedralGenSet_eq_top (n : ℕ) :
    Subgroup.closure (dihedralGenSet n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hr1 : DihedralGroup.r (1 : ZMod n) ∈ Subgroup.closure (dihedralGenSet n) :=
    Subgroup.subset_closure (by simp)
  have hs0 : DihedralGroup.sr (0 : ZMod n) ∈ Subgroup.closure (dihedralGenSet n) :=
    Subgroup.subset_closure (by simp)
  rcases eq_or_ne n 0 with rfl | hn0
  · have hz : ∀ k : ℤ, DihedralGroup.r (k : ZMod 0) ∈ Subgroup.closure (dihedralGenSet 0) := by
      intro k
      simpa [DihedralGroup.r_one_zpow] using Subgroup.zpow_mem _ hr1 k
    rcases x with k | k
    · exact hz k
    · have hk : DihedralGroup.r (-k : ℤ) ∈ Subgroup.closure (dihedralGenSet 0) := hz (-k)
      simpa using Subgroup.mul_mem _ hk hs0
  · have : NeZero n := ⟨hn0⟩
    have hn : ∀ k : ZMod n, DihedralGroup.r k ∈ Subgroup.closure (dihedralGenSet n) := by
      intro k
      rw [← ZMod.natCast_zmod_val k, ← DihedralGroup.r_one_pow]
      exact Subgroup.pow_mem _ hr1 k.val
    rcases x with k | k
    · exact hn k
    · simpa using Subgroup.mul_mem _ (hn (-k)) hs0

lemma r_one_ne_r_neg_one {n : ℕ} (hn : 3 ≤ n) :
    (DihedralGroup.r 1 : DihedralGroup n) ≠ DihedralGroup.r (-1) := by
  intro h
  have h0 := congrArg (fun x : ZMod n ↦ x + 1) (DihedralGroup.r.inj h)
  have h2 : ((2 : ℕ) : ZMod n) = (0 : ℕ) := by
    simpa [one_add_one_eq_two] using h0
  rw [natCast_zmod_injOn (by omega) (by omega)] at h2
  omega

/-- The dihedral group automorphism inverting rotations (`r i ↦ r (-i)`) and negating
reflection indices (`sr i ↦ sr (-i)`), fixing `sr 0` and swapping `r 1` with `r (-1)`. -/
def flipRot (n : ℕ) : DihedralGroup n ≃* DihedralGroup n where
  toFun
    | .r i => .r (-i)
    | .sr i => .sr (-i)
  invFun
    | .r i => .r (-i)
    | .sr i => .sr (-i)
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro (i | i) <;> simp
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]

@[simp]
lemma flipRot_r (n : ℕ) (i : ZMod n) : flipRot n (DihedralGroup.r i) = DihedralGroup.r (-i) := rfl

@[simp]
lemma flipRot_sr (n : ℕ) (i : ZMod n) :
    flipRot n (DihedralGroup.sr i) = DihedralGroup.sr (-i) := rfl

/-- Image of a `RelatorState` under a group automorphism `φ : G ≃* G`. -/
def mapState {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) : RelatorState G :=
  ⟨st.moves.map φ⟩

lemma mapState_def {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) :
    mapState φ st = ⟨st.moves.map φ⟩ := rfl

@[simp, grind =]
lemma mapState_moves {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) :
    (mapState φ st).moves = st.moves.map φ := rfl

@[simp, grind =]
lemma mapState_word {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) :
    (mapState φ st).word = φ st.word := by
  rcases st with ⟨ms⟩
  simp [mapState, RelatorState.word_def, List.map_reverse, map_list_prod]

private lemma mapState_visited {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) :
    (mapState φ st).visited = st.visited.map φ := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil => simp [mapState]
  | cons s ms ih =>
      simp only [mapState]
      rw [List.map_cons, RelatorState.visited_mk_cons, RelatorState.visited_mk_cons,
        List.map_cons, ← ih, map_mul, ← mapState_word φ ⟨ms⟩]
      rfl

@[simp, grind =]
lemma mapState_step {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) (s : G) :
    mapState φ (st.step s) = (mapState φ st).step (φ s) := by
  ext
  simp [mapState_moves]

private lemma mapState_lastMove {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) :
    (mapState φ st).lastMove = st.lastMove.map φ := by
  rcases st with ⟨_ | ⟨s, ms⟩⟩ <;> rfl

private lemma mapState_isRelatorMove_iff {G : Type*} [Group G] (φ : G ≃* G)
    (st : RelatorState G) (s : G) :
    (mapState φ st).IsRelatorMove (φ s) ↔ st.IsRelatorMove s := by
  rw [RelatorState.isRelatorMove_def, RelatorState.isRelatorMove_def, mapState_word,
    mapState_visited, ← map_mul, List.mem_map_of_injective φ.injective]

private lemma mapState_isNoRepeat_iff {G : Type*} [Group G] (φ : G ≃* G) (st : RelatorState G) :
    (mapState φ st).IsNoRepeat ↔ st.IsNoRepeat := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil =>
      change (mapState φ (initialState G)).IsNoRepeat ↔ (initialState G).IsNoRepeat
      have h0 : mapState φ (initialState G) = initialState G := by
        ext; simp [mapState_moves]
      rw [h0]
  | cons s ms ih =>
      change (mapState φ ((⟨ms⟩ : RelatorState G).step s)).IsNoRepeat ↔
        ((⟨ms⟩ : RelatorState G).step s).IsNoRepeat
      rw [mapState_step, RelatorState.isNoRepeat_step_iff, RelatorState.isNoRepeat_step_iff,
        mapState_isRelatorMove_iff, ih]

private lemma mapState_isLegalMove_iff {G : Type*} [Group G] {S : Set G} (φ : G ≃* G)
    (hS : ∀ x, φ x ∈ symmGenSet S ↔ x ∈ symmGenSet S) (st : RelatorState G) (s : G) :
    (mapState φ st).IsLegalMove S (φ s) ↔ st.IsLegalMove S s := by
  rw [RelatorState.isLegalMove_iff, RelatorState.isLegalMove_iff, hS s, mapState_lastMove]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h prev hprev
    have hneq := h (φ prev) (Option.mem_map_of_mem φ hprev)
    rw [← map_inv] at hneq
    exact fun hs ↦ hneq (congrArg φ hs)
  · intro h prev' hprev'
    rcases Option.mem_map.mp hprev' with ⟨prev, hprev, rfl⟩
    rw [← map_inv]
    exact fun hs ↦ h prev hprev (φ.injective hs)

lemma currentWinsREL_mapState_iff {G : Type*} [Group G] [Finite G] {S : Set G}
    (φ : G ≃* G) (hS : ∀ x, φ x ∈ symmGenSet S ↔ x ∈ symmGenSet S)
    (st : RelatorState G) (hst : st.IsNoRepeat) :
    currentWinsREL S (mapState φ st) ↔ currentWinsREL S st := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hno' : (mapState φ st).IsNoRepeat := (mapState_isNoRepeat_iff φ st).mpr hst
    rw [currentWinsREL_iff hno', currentWinsREL_iff hst]
    constructor
    · rintro ⟨t, ht_leg, ht_win⟩
      obtain ⟨s, rfl⟩ := φ.surjective t
      have hs_leg := (mapState_isLegalMove_iff φ hS st s).mp ht_leg
      refine ⟨s, hs_leg, ?_⟩
      rcases ht_win with hrel | hnotwin
      · exact Or.inl ((mapState_isRelatorMove_iff φ st s).mp hrel)
      · by_cases hrel : st.IsRelatorMove s
        · exact Or.inl hrel
        · right
          have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
          have hstep := ih _ hlt (st.step s) (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hst⟩) rfl
          rw [← mapState_step] at hnotwin
          exact fun h ↦ hnotwin (hstep.mpr h)
    · rintro ⟨s, hs_leg, hs_win⟩
      refine ⟨φ s, (mapState_isLegalMove_iff φ hS st s).mpr hs_leg, ?_⟩
      rcases hs_win with hrel | hnotwin
      · exact Or.inl ((mapState_isRelatorMove_iff φ st s).mpr hrel)
      · by_cases hrel : st.IsRelatorMove s
        · exact Or.inl ((mapState_isRelatorMove_iff φ st s).mpr hrel)
        · right
          have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
          have hstep := ih _ hlt (st.step s) (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hst⟩) rfl
          rw [← mapState_step]
          exact fun h ↦ hnotwin (hstep.mp h)

lemma flipRot_mem_symmGenSet {n : ℕ} (x : DihedralGroup n) :
    flipRot n x ∈ symmGenSet (dihedralGenSet n) ↔ x ∈ symmGenSet (dihedralGenSet n) := by
  rcases x with i | i
  · simp [neg_eq_iff_eq_neg]; tauto
  · simp

end GeneratingSets

/-! ### 2. Coxeter Generating Set and Isomorphism with `Z_{2n}` -/

section Coxeter

/-- The bijection `DihedralGroup n ≃ Multiplicative (ZMod (2 * n))` matching the Coxeter
Cayley graph `(D_n, {s, t})` with the `2n`-cycle `(Z_{2n}, {1})`. -/
def coxeterToZModEquiv (n : ℕ) [NeZero n] :
    DihedralGroup n ≃ Multiplicative (ZMod (2 * n)) where
  toFun
    | .r k => Multiplicative.ofAdd ((2 * k.val : ℕ) : ZMod (2 * n))
    | .sr k => Multiplicative.ofAdd ((2 * (-k).val + 1 : ℕ) : ZMod (2 * n))
  invFun y :=
    let v := (Multiplicative.toAdd y).val
    if v % 2 = 0 then DihedralGroup.r (v / 2 : ℕ) else DihedralGroup.sr (-((v / 2 : ℕ) : ZMod n))
  left_inv x := by
    rcases x with k | k
    · have hlt : 2 * k.val < 2 * n := by have := ZMod.val_lt k; omega
      have hval : ((2 * k.val : ℕ) : ZMod (2 * n)).val = 2 * k.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      dsimp only
      rw [toAdd_ofAdd, hval]
      split_ifs with hmod
      · rw [Nat.mul_div_right _ (by omega), ZMod.natCast_zmod_val]
      · omega
    · have hlt : 2 * (-k).val + 1 < 2 * n := by have := ZMod.val_lt (-k); omega
      have hval : ((2 * (-k).val + 1 : ℕ) : ZMod (2 * n)).val = 2 * (-k).val + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hdiv : (2 * (-k).val + 1) / 2 = (-k).val := by omega
      dsimp only
      rw [toAdd_ofAdd, hval]
      split_ifs with hmod
      · omega
      · rw [hdiv, ZMod.natCast_zmod_val, neg_neg]
  right_inv y := by
    have hlt : (Multiplicative.toAdd y).val < 2 * n := ZMod.val_lt _
    have hdiv : (Multiplicative.toAdd y).val / 2 < n := by omega
    have hval : (((Multiplicative.toAdd y).val / 2 : ℕ) : ZMod n).val =
        (Multiplicative.toAdd y).val / 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv]
    by_cases hmod : (Multiplicative.toAdd y).val % 2 = 0
    · simp only [hmod, ↓reduceIte, hval]
      have heq : 2 * ((Multiplicative.toAdd y).val / 2) = (Multiplicative.toAdd y).val := by omega
      rw [heq, ZMod.natCast_zmod_val, ofAdd_toAdd]
    · simp only [hmod, ↓reduceIte, neg_neg, hval]
      have heq : 2 * ((Multiplicative.toAdd y).val / 2) + 1 =
          (Multiplicative.toAdd y).val := by omega
      rw [heq, ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma two_mul_val_sub_one {n : ℕ} [NeZero n] (k : ZMod n) :
    ((2 * (k - 1).val + 1 : ℕ) : ZMod (2 * n)) = ((2 * k.val : ℕ) : ZMod (2 * n)) - 1 := by
  have hk : k.val < n := ZMod.val_lt k
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk_eq : k = 0 := by rw [← ZMod.natCast_zmod_val k, hk0, Nat.cast_zero]
    subst hk_eq
    have hn : 0 < n := NeZero.pos n
    have hneg : (-1 : ZMod n).val = n - 1 := by
      have : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hn, Nat.cast_one, ZMod.natCast_self, zero_sub]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [zero_sub, hneg, hk0]
    have h2 : ((2 * (n - 1) + 1 : ℕ) : ZMod (2 * n)) + 1 = 0 := by
      have hnat : 2 * (n - 1) + 1 + 1 = 2 * n := by omega
      rw [← Nat.cast_one (R := ZMod (2 * n)), ← Nat.cast_add, hnat, ZMod.natCast_self]
    exact eq_sub_of_add_eq (by simpa using h2)
  · have hpos : (1 : ZMod n).val ≤ k.val := by
      rcases eq_or_ne n 1 with rfl | hne1
      · exact absurd hkpos (by omega)
      · have hv1 : (1 : ZMod n).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
    have hsub : (k - 1).val = k.val - 1 := by
      have hk1 : k - 1 = ((k.val - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hk1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    have hnat : 2 * (k.val - 1) + 1 + 1 = 2 * k.val := by omega
    apply eq_sub_of_add_eq
    rw [← Nat.cast_one (R := ZMod (2 * n)), ← Nat.cast_add, hnat]

private lemma two_mul_val_add_one {n : ℕ} [NeZero n] (m : ZMod n) :
    ((2 * (m + 1).val : ℕ) : ZMod (2 * n)) = ((2 * m.val + 1 : ℕ) : ZMod (2 * n)) + 1 := by
  have hm : m.val < n := ZMod.val_lt m
  rcases eq_or_ne (m.val + 1) n with hm1 | hm1
  · have hm_eq : m + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val m, ← Nat.cast_one, ← Nat.cast_add, hm1, ZMod.natCast_self]
    rw [hm_eq, ZMod.val_zero, mul_zero, Nat.cast_zero]
    symm
    have hnat : 2 * m.val + 1 + 1 = 2 * n := by omega
    rw [← Nat.cast_one (R := ZMod (2 * n)), ← Nat.cast_add, hnat, ZMod.natCast_self]
  · have hlt : m.val + 1 < n := by omega
    have hadd : (m + 1).val = m.val + 1 := by
      have hm' : m + 1 = ((m.val + 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hm', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hadd]
    have hnat : 2 * m.val + 1 + 1 = 2 * (m.val + 1) := by omega
    rw [← Nat.cast_one (R := ZMod (2 * n)), ← Nat.cast_add, hnat]

/-- Example 3.1: for `n ≥ 2`, the undirected
Cayley graph of `(DihedralGroup n, {sr 0, sr 1})` is isomorphic to the Cayley graph of
`(Multiplicative (ZMod (2 * n)), {ofAdd 1})`. -/
def coxeterCayleyIso (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    SimpleGraph.Iso
      (SimpleGraph.mulCayley (coxeterGenSet n))
      (SimpleGraph.mulCayley
        ({Multiplicative.ofAdd (1 : ZMod (2 * n))} : Set (Multiplicative (ZMod (2 * n))))) where
  toEquiv := coxeterToZModEquiv n
  map_rel_iff' := by
    intro u v
    have hstep0 : ∀ a : DihedralGroup n,
        (coxeterToZModEquiv n (a * DihedralGroup.sr 0) =
            coxeterToZModEquiv n a * Multiplicative.ofAdd 1 ∧
          coxeterToZModEquiv n (a * DihedralGroup.sr 1) =
            coxeterToZModEquiv n a * (Multiplicative.ofAdd 1)⁻¹) ∨
        (coxeterToZModEquiv n (a * DihedralGroup.sr 0) =
            coxeterToZModEquiv n a * (Multiplicative.ofAdd 1)⁻¹ ∧
          coxeterToZModEquiv n (a * DihedralGroup.sr 1) =
            coxeterToZModEquiv n a * Multiplicative.ofAdd 1) := by
      intro a
      rcases a with k | k
      · left
        simp only [DihedralGroup.r_mul_sr, zero_sub, coxeterToZModEquiv, Equiv.coe_fn_mk, neg_neg]
        constructor
        · rw [← ofAdd_add, Nat.cast_add, Nat.cast_one]
        · rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg,
            show -(1 - k) = k - 1 by ring, two_mul_val_sub_one]
      · right
        simp only [DihedralGroup.sr_mul_sr, zero_sub, coxeterToZModEquiv, Equiv.coe_fn_mk]
        constructor
        · rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
          congr 1
          push_cast
          ring
        · rw [← ofAdd_add, show 1 - k = -k + 1 by ring, two_mul_val_add_one]
    have h1ne : (1 : ZMod (2 * n)) ≠ 0 := by
      intro h
      have hv : ((1 : ℕ) : ZMod (2 * n)) = ((0 : ℕ) : ZMod (2 * n)) := by simpa using h
      rw [natCast_zmod_injOn (by omega) (by omega)] at hv
      omega
    have hadjD : (SimpleGraph.mulCayley (coxeterGenSet n)).Adj u v ↔
        v = u * DihedralGroup.sr 0 ∨ v = u * DihedralGroup.sr 1 := by
      rw [SimpleGraph.mulCayley_adj]
      constructor
      · rintro ⟨_, hmem | hmem⟩
        · rcases hmem with h | h
          · exact Or.inl (eq_mul_of_inv_mul_eq h)
          · exact Or.inr (eq_mul_of_inv_mul_eq h)
        · have h' : u⁻¹ * v ∈ coxeterGenSet n := by
            rcases hmem with h | h
            · rw [← inv_inv (u⁻¹ * v), mul_inv_rev, inv_inv, h]
              simp
            · rw [← inv_inv (u⁻¹ * v), mul_inv_rev, inv_inv, h]
              simp
          rcases h' with h | h
          · exact Or.inl (eq_mul_of_inv_mul_eq h)
          · exact Or.inr (eq_mul_of_inv_mul_eq h)
      · rintro (rfl | rfl)
        · refine ⟨fun h ↦ ?_, Or.inl (by simp)⟩
          have hs : (1 : DihedralGroup n) = DihedralGroup.sr 0 := by
            simpa using congrArg (u⁻¹ * ·) h
          rw [DihedralGroup.one_def] at hs
          cases hs
        · refine ⟨fun h ↦ ?_, Or.inl (by simp)⟩
          have hs : (1 : DihedralGroup n) = DihedralGroup.sr 1 := by
            simpa using congrArg (u⁻¹ * ·) h
          rw [DihedralGroup.one_def] at hs
          cases hs
    have hadjZ : (SimpleGraph.mulCayley
        ({Multiplicative.ofAdd (1 : ZMod (2 * n))} : Set (Multiplicative (ZMod (2 * n))))).Adj
        (coxeterToZModEquiv n u) (coxeterToZModEquiv n v) ↔
        coxeterToZModEquiv n v = coxeterToZModEquiv n u * Multiplicative.ofAdd 1 ∨
          coxeterToZModEquiv n v = coxeterToZModEquiv n u * (Multiplicative.ofAdd 1)⁻¹ := by
      rw [SimpleGraph.mulCayley_adj]
      constructor
      · rintro ⟨_, hmem | hmem⟩
        · rw [Set.mem_singleton_iff] at hmem
          exact Or.inl (eq_mul_of_inv_mul_eq hmem)
        · rw [Set.mem_singleton_iff] at hmem
          right
          have h' := congrArg (·⁻¹) hmem
          rw [mul_inv_rev, inv_inv] at h'
          exact eq_mul_of_inv_mul_eq h'
      · rintro (h | h)
        · refine ⟨fun heq ↦ h1ne ?_, Or.inl ?_⟩
          · have heq' := congrArg ((coxeterToZModEquiv n u)⁻¹ * ·) h
            rw [← heq, inv_mul_cancel, inv_mul_cancel_left] at heq'
            exact congrArg Multiplicative.toAdd heq'.symm
          · rw [Set.mem_singleton_iff, h, inv_mul_cancel_left]
        · refine ⟨fun heq ↦ h1ne ?_, Or.inr ?_⟩
          · have heq' := congrArg ((coxeterToZModEquiv n u)⁻¹ * ·) h
            rw [← heq, inv_mul_cancel, inv_mul_cancel_left] at heq'
            simpa using (congrArg Multiplicative.toAdd heq').symm
          · rw [Set.mem_singleton_iff, h, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    rw [hadjD, hadjZ]
    rcases hstep0 u with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · constructor
      · rintro (hv | hv)
        · exact Or.inl ((coxeterToZModEquiv n).injective (hv.trans h0.symm))
        · exact Or.inr ((coxeterToZModEquiv n).injective (hv.trans h1.symm))
      · rintro (rfl | rfl)
        · exact Or.inl h0
        · exact Or.inr h1
    · constructor
      · rintro (hv | hv)
        · exact Or.inr ((coxeterToZModEquiv n).injective (hv.trans h1.symm))
        · exact Or.inl ((coxeterToZModEquiv n).injective (hv.trans h0.symm))
      · rintro (rfl | rfl)
        · exact Or.inr h0
        · exact Or.inl h1

private lemma zmod_one_ne_zero (m : ℕ) (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hv : ((1 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by simpa using h
  rw [natCast_zmod_injOn (by omega) (by omega)] at hv
  omega

private lemma zmod_one_ne_neg_one (m : ℕ) (hm : 3 ≤ m) : (1 : ZMod m) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
    have h' := congrArg (· + 1) h
    simpa [one_add_one_eq_two] using h'
  rw [natCast_zmod_injOn (by omega) (by omega)] at h2
  omega

private lemma zmod_symmGenSet_iff (m : ℕ) (x : Multiplicative (ZMod m)) :
    x ∈ symmGenSet ({Multiplicative.ofAdd (1 : ZMod m)} : Set (Multiplicative (ZMod m))) ↔
      x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd (-1) := by
  simp only [mem_symmGenSet, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      rw [← inv_inv x, h, ofAdd_neg]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      rw [← ofAdd_neg, neg_neg]

private def zmodEvenInv (n : ℕ) (st : RelatorState (Multiplicative (ZMod (2 * n)))) : Prop :=
  st.IsNoRepeat ∧
    ((st = initialState (Multiplicative (ZMod (2 * n)))) ∨
      ∃ d : ZMod (2 * n), (d = 1 ∨ d = -1) ∧
        1 ≤ st.turn ∧ st.turn ≤ 2 * n - 1 ∧
        st.lastMove = some (Multiplicative.ofAdd d) ∧
        st.word = Multiplicative.ofAdd ((st.turn : ZMod (2 * n)) * d) ∧
        st.visited = ((List.range (st.turn + 1)).reverse.map
          (fun j : ℕ ↦ Multiplicative.ofAdd ((j : ZMod (2 * n)) * d))))

private lemma zmod_isLegalMove_d (n : ℕ) (hn : 2 ≤ n)
    {st : RelatorState (Multiplicative (ZMod (2 * n)))} {d : ZMod (2 * n)}
    (hd : d = 1 ∨ d = -1) (hlast : st.lastMove = some (Multiplicative.ofAdd d)) :
    st.IsLegalMove {Multiplicative.ofAdd (1 : ZMod (2 * n))} (Multiplicative.ofAdd d) := by
  rw [RelatorState.isLegalMove_iff, zmod_symmGenSet_iff]
  refine ⟨?_, ?_⟩
  · rcases hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro prev hprev
    rw [hlast, Option.mem_def, Option.some.injEq] at hprev
    subst hprev
    rw [← ofAdd_neg]
    intro h
    have h' := congrArg Multiplicative.toAdd h
    rcases hd with rfl | rfl
    · exact zmod_one_ne_neg_one (2 * n) (by omega) h'
    · simp only [toAdd_ofAdd, neg_neg] at h'
      exact zmod_one_ne_neg_one (2 * n) (by omega) h'.symm

private lemma zmod_relator_at_last (n : ℕ) [NeZero n]
    {st : RelatorState (Multiplicative (ZMod (2 * n)))} {d : ZMod (2 * n)}
    (hturn : st.turn = 2 * n - 1)
    (hword : st.word = Multiplicative.ofAdd ((st.turn : ZMod (2 * n)) * d)) :
    st.IsRelatorMove (Multiplicative.ofAdd d) := by
  have hn := NeZero.pos n
  have h2n : st.turn + 1 = 2 * n := by omega
  have hmul : st.word * Multiplicative.ofAdd d = 1 := by
    rw [hword, ← ofAdd_add]
    have hcast : ((st.turn : ZMod (2 * n)) + 1) = ((2 * n : ℕ) : ZMod (2 * n)) := by
      rw [← Nat.cast_one, ← Nat.cast_add, h2n]
    have hsum : (st.turn : ZMod (2 * n)) * d + d = 0 := by
      calc (st.turn : ZMod (2 * n)) * d + d
          = ((st.turn : ZMod (2 * n)) + 1) * d := by ring
        _ = ((2 * n : ℕ) : ZMod (2 * n)) * d := by rw [hcast]
        _ = 0 := by simp
    rw [hsum]; rfl
  rw [RelatorState.isRelatorMove_def, hmul]
  exact RelatorState.one_mem_visited st

private lemma zmod_only_move_d (n : ℕ) {st : RelatorState (Multiplicative (ZMod (2 * n)))}
    {s : Multiplicative (ZMod (2 * n))} {d : ZMod (2 * n)}
    (hd : d = 1 ∨ d = -1) (hlast : st.lastMove = some (Multiplicative.ofAdd d))
    (hs_leg : st.IsLegalMove {Multiplicative.ofAdd (1 : ZMod (2 * n))} s) :
    s = Multiplicative.ofAdd d := by
  have hm := (zmod_symmGenSet_iff (2 * n) s).mp hs_leg.1
  have hne := hs_leg.2 (Multiplicative.ofAdd d) (by simp [hlast])
  rw [← ofAdd_neg] at hne
  rcases hd with rfl | rfl
  · exact hm.resolve_right hne
  · simp only [neg_neg] at hne; exact hm.resolve_left hne

private lemma zmod_even_step_inv (n : ℕ) (hn : 2 ≤ n)
    {st : RelatorState (Multiplicative (ZMod (2 * n)))}
    {s : Multiplicative (ZMod (2 * n))}
    (hinv : zmodEvenInv n st)
    (hs_leg : st.IsLegalMove {Multiplicative.ofAdd (1 : ZMod (2 * n))} s)
    (hlt : st.turn < 2 * n - 1) :
    ¬ st.IsRelatorMove s ∧ zmodEvenInv n (st.step s) := by
  rcases hinv with ⟨hno, hst | ⟨d, hd, _, _, hlast, hword, hvis⟩⟩
  · subst hst
    rw [RelatorState.isLegalMove_initial_iff, zmod_symmGenSet_iff] at hs_leg
    obtain ⟨d, hd, hs_eq⟩ :
        ∃ d : ZMod (2 * n), (d = 1 ∨ d = -1) ∧ s = Multiplicative.ofAdd d := by
      rcases hs_leg with rfl | rfl
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨-1, Or.inr rfl, rfl⟩
    have hnotrel : ¬ (initialState (Multiplicative (ZMod (2 * n)))).IsRelatorMove s := by
      rw [hs_eq]
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_singleton]
      intro h
      have h0 : d = 0 := congrArg Multiplicative.toAdd h
      rcases hd with rfl | rfl
      · exact zmod_one_ne_zero (2 * n) (by omega) h0
      · exact zmod_one_ne_zero (2 * n) (by omega) (neg_eq_zero.mp h0)
    refine ⟨hnotrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, Or.inr ?_⟩
    refine ⟨d, hd, by simp, by simp; omega, by simp [hs_eq], by simp [hs_eq], ?_⟩
    simp [List.range_succ, hs_eq]
  · have hs_eq := zmod_only_move_d n hd hlast hs_leg
    have hnotrel : ¬ st.IsRelatorMove s := by
      rw [hs_eq]
      simp only [RelatorState.isRelatorMove_def, hword, hvis, ← ofAdd_add,
        List.mem_map, List.mem_reverse, List.mem_range]
      rintro ⟨j, hj, hjeq⟩
      have hmul : (j : ZMod (2 * n)) * d = ((st.turn + 1 : ℕ) : ZMod (2 * n)) * d := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
          congrArg Multiplicative.toAdd hjeq
      have hj_eq : (j : ZMod (2 * n)) = ((st.turn + 1 : ℕ) : ZMod (2 * n)) := by
        rcases hd with rfl | rfl
        · simpa using hmul
        · simpa using congrArg Neg.neg hmul
      rw [natCast_zmod_injOn (by omega) (by omega)] at hj_eq
      omega
    refine ⟨hnotrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, Or.inr ?_⟩
    refine ⟨d, hd, by simp, by simp; omega, by simp [hs_eq], ?_, ?_⟩
    · simp only [RelatorState.word_step, hs_eq, hword, RelatorState.turn_step, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, ofAdd_add]
    · simp only [RelatorState.visited_step, hs_eq, hword, hvis, RelatorState.turn_step,
        List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.map_cons, List.singleton_append]
      congr 2
      rw [← ofAdd_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- For `n ≥ 2`, Player 2 has a winning strategy in
`REL(Multiplicative (ZMod (2 * n)), {ofAdd 1})`. -/
theorem hasWinningStrategyREL_zmod_even (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    HasWinningStrategyREL
      ({Multiplicative.ofAdd (1 : ZMod (2 * n))} : Set (Multiplicative (ZMod (2 * n)))) 1 := by
  refine hasWinningStrategyREL_of_invariant
    (fun st ↦ match st.lastMove with | some s => s | none => Multiplicative.ofAdd 1)
    (zmodEvenInv n) ⟨RelatorState.isNoRepeat_initial, Or.inl rfl⟩ (fun _ h ↦ h.1) ?_ ?_
  · intro st hinv hturn
    have hnotinit : st ≠ initialState (Multiplicative (ZMod (2 * n))) :=
      fun h ↦ by rw [h, RelatorState.turn_initial] at hturn; omega
    rcases hinv.2.resolve_left hnotinit with ⟨d, hd, _, hle, hlast, hword, _⟩
    have hσ : (match st.lastMove with | some s => s | none => Multiplicative.ofAdd 1) =
        Multiplicative.ofAdd d := by simp [hlast]
    rw [hσ]
    have hleg := zmod_isLegalMove_d n hn hd hlast
    refine ⟨hleg, ?_⟩
    by_cases hlt : st.turn < 2 * n - 1
    · exact Or.inr (zmod_even_step_inv n hn hinv hleg hlt).2
    · exact Or.inl (zmod_relator_at_last n (by omega) hword)
  · intro st hinv hturn s hs_leg
    have hlt : st.turn < 2 * n - 1 := by
      rcases hinv.2 with rfl | ⟨_, _, _, hle, _⟩
      · simp; omega
      · have hne : st.turn ≠ 2 * n - 1 := fun heq ↦ by rw [heq] at hturn; omega
        omega
    exact zmod_even_step_inv n hn hinv hs_leg hlt

/-- For `n ≥ 2`, Player 1 has a winning strategy in
`RAV(Multiplicative (ZMod (2 * n)), {ofAdd 1})`. -/
theorem hasWinningStrategyRAV_zmod_even (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    HasWinningStrategyRAV
      ({Multiplicative.ofAdd (1 : ZMod (2 * n))} : Set (Multiplicative (ZMod (2 * n)))) 0 := by
  refine hasWinningStrategyRAV_of_invariant
    (fun st ↦ match st.lastMove with | some s => s | none => Multiplicative.ofAdd 1)
    (zmodEvenInv n) ⟨RelatorState.isNoRepeat_initial, Or.inl rfl⟩ (fun _ h ↦ h.1) ?_ ?_
  · intro st hinv hturn
    rcases hinv.2 with rfl | ⟨d, hd, _, hle, hlast, _, _⟩
    · simp only [RelatorState.lastMove_initial]
      have hleg : (initialState (Multiplicative (ZMod (2 * n)))).IsLegalMove
          {Multiplicative.ofAdd (1 : ZMod (2 * n))} (Multiplicative.ofAdd 1) := by
        simp [RelatorState.isLegalMove_initial_iff, mem_symmGenSet]
      have hstep := zmod_even_step_inv n hn hinv hleg (by simp; omega)
      exact ⟨hleg, hstep.1, hstep.2⟩
    · have hlt : st.turn < 2 * n - 1 := by
        have hne : st.turn ≠ 2 * n - 1 := fun heq ↦ by rw [heq] at hturn; omega
        omega
      have hσ : (match st.lastMove with | some s => s | none => Multiplicative.ofAdd 1) =
          Multiplicative.ofAdd d := by simp [hlast]
      rw [hσ]
      have hleg := zmod_isLegalMove_d n hn hd hlast
      have hstep := zmod_even_step_inv n hn hinv hleg hlt
      exact ⟨hleg, hstep.1, hstep.2⟩
  · intro st hinv hturn s hs_leg hnotrel
    have hnotinit : st ≠ initialState (Multiplicative (ZMod (2 * n))) :=
      fun h ↦ by rw [h, RelatorState.turn_initial] at hturn; omega
    rcases hinv.2.resolve_left hnotinit with ⟨d, hd, _, hle, hlast, hword, _⟩
    have hs_eq := zmod_only_move_d n hd hlast hs_leg
    have hlt : st.turn < 2 * n - 1 := by
      by_contra hge
      exact hnotrel (hs_eq ▸ zmod_relator_at_last n (by omega) hword)
    exact (zmod_even_step_inv n hn hinv hs_leg hlt).2

private lemma one_not_mem_zmod_singleton (n : ℕ) (hn : 2 ≤ n) :
    (1 : Multiplicative (ZMod (2 * n))) ∉
      ({Multiplicative.ofAdd (1 : ZMod (2 * n))} : Set (Multiplicative (ZMod (2 * n)))) := by
  simp only [Set.mem_singleton_iff]
  exact fun h ↦ zmod_one_ne_zero (2 * n) (by omega) (congrArg Multiplicative.toAdd h).symm

/-- Example 3.1: for `n ≥ 3`, Player 2 has a
winning strategy in `REL(DihedralGroup n, coxeterGenSet n)`. -/
theorem hasWinningStrategyREL_coxeter (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    HasWinningStrategyREL (coxeterGenSet n) 1 := by
  rw [hasWinningStrategyREL_iff_of_mulCayleyIso (one_not_mem_coxeterGenSet n)
    (one_not_mem_zmod_singleton n (by omega)) (coxeterCayleyIso n (by omega)) 1]
  exact hasWinningStrategyREL_zmod_even n (by omega)

/-- Example 3.1: for `n ≥ 3`, Player 1 has a
winning strategy in `RAV(DihedralGroup n, coxeterGenSet n)`. -/
theorem hasWinningStrategyRAV_coxeter (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    HasWinningStrategyRAV (coxeterGenSet n) 0 := by
  rw [hasWinningStrategyRAV_iff_of_mulCayleyIso (one_not_mem_coxeterGenSet n)
    (one_not_mem_zmod_singleton n (by omega)) (coxeterCayleyIso n (by omega)) 0]
  exact hasWinningStrategyRAV_zmod_even n (by omega)

end Coxeter

end Papers.arxiv_2011_08915
