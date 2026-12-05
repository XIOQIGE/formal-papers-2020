module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_MLLPolyTime
public import Papers.arxiv_2012_01102.Part1_Size

/-!
# NP Certificate Verifier and Soundness for `GS` Provability

Defines a fixed-stride natural-number list certificate format and Boolean verifier `verifyGSProof`
for cut-free `GS = {ai↓, ss↓, p↓}` derivations, including a polynomial-time iterative module-closure
primality test (`isPrimeB`) for prime skeletons of `p↓` steps. Establishes:
- exact primality characterization `isPrimeB_eq_true_iff`;
- soundness `verifyGSProof_sound` (`verifyGSProof (graphToNatList G) wList = true → Proves GS G`).

Completeness, polynomial-time computability of `verifyGSProof`, and the main theorem
`gs_proves_inNP` are proved in `Part1_GSInNP`. All results use only standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic Computability

public section

/-! ### 1. Fixed-Stride Certificate Layout and Atom Decoding -/

/-- Fixed stride of one graph block for vertex bound `N`. -/
public def gStride (N : ℕ) : ℕ := 1 + N + N * N
public theorem gStride_def (N : ℕ) : gStride N = 1 + N + N * N := by rfl

/-- Fixed stride of one step-witness block for vertex bound `N`. -/
public def wStride (N : ℕ) : ℕ := 3 + 2 * N + N * N
public theorem wStride_def (N : ℕ) : wStride N = 3 + 2 * N + N * N := by rfl

/-- Start index of the `t`-th graph block in `wList`. -/
public def gBase (N t : ℕ) : ℕ := 1 + t * gStride N
public theorem gBase_def (N t : ℕ) : gBase N t = 1 + t * gStride N := by rfl

/-- Start index of the `t`-th step-witness block in `wList` for a `k`-step derivation. -/
public def wBase (N k t : ℕ) : ℕ := 1 + (k + 1) * gStride N + t * wStride N
public theorem wBase_def (N k t : ℕ) :
    wBase N k t = 1 + (k + 1) * gStride N + t * wStride N := by rfl

/-- Inverse of `atomToNat`: `2k ↦ pos k`, `2k + 1 ↦ neg k`. -/
public def natToAtom (n : ℕ) : Atom :=
  if n % 2 = 0 then .pos (n / 2) else .neg (n / 2)

public theorem natToAtom_def (n : ℕ) :
    natToAtom n = if n % 2 = 0 then .pos (n / 2) else .neg (n / 2) := by rfl

@[simp] public theorem atomToNat_natToAtom (n : ℕ) : atomToNat (natToAtom n) = n := by
  rw [natToAtom_def]
  split_ifs with h <;> simp [atomToNat_pos, atomToNat_neg] <;> omega

@[simp] public theorem natToAtom_atomToNat (a : Atom) : natToAtom (atomToNat a) = a := by
  cases a with
  | pos k =>
    rw [atomToNat_pos, natToAtom_def]
    have h1 : 2 * k % 2 = 0 := Nat.mul_mod_right 2 k
    have h2 : 2 * k / 2 = k := Nat.mul_div_right k (by decide : 0 < 2)
    simp only [h1, ↓reduceIte, h2]
  | neg k =>
    rw [atomToNat_neg, natToAtom_def]
    have h1 : (2 * k + 1) % 2 ≠ 0 := by rw [Nat.mul_add_mod]; decide
    have h2 : (2 * k + 1) / 2 = k := by
      rw [Nat.mul_add_div (by decide : 0 < 2)]; simp
    simp only [h1, ↓reduceIte, h2]

/-- Boolean duality test on `atomToNat`-encoded literals: `true` iff
`natToAtom x = (natToAtom y)̄`. -/
public def isDualNatB (x y : ℕ) : Bool :=
  (!(decide (x % 2 = 1)) && decide (y = x + 1)) ||
    (decide (x % 2 = 1) && decide (x = y + 1))

public theorem isDualNatB_def (x y : ℕ) :
    isDualNatB x y =
      ((!(decide (x % 2 = 1)) && decide (y = x + 1)) ||
        (decide (x % 2 = 1) && decide (x = y + 1))) := by rfl

public theorem isDualNatB_eq_true_iff (x y : ℕ) :
    isDualNatB x y = true ↔ natToAtom x = atomDual (natToAtom y) := by
  rw [isDualNatB_def, natToAtom_def, natToAtom_def]
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · simp only [hx, hy, ↓reduceIte, atomDual_pos, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, reduceCtorEq, iff_false]
    omega
  · simp only [hx, hy, ↓reduceIte, atomDual_neg, show ¬ (0 = 1) by decide, decide_false,
      Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, decide_eq_true_eq,
      LinearLogic.Literal.pos.injEq]
    change y = x + 1 ↔ x / 2 = y / 2
    omega
  · have hx1 : x % 2 = 1 := by omega
    simp only [hy, hx1, show ¬ (1 = 0) by decide, ↓reduceIte, atomDual_pos, decide_true,
      Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or, decide_eq_true_eq,
      LinearLogic.Literal.neg.injEq]
    change x = y + 1 ↔ x / 2 = y / 2
    omega
  · have hx1 : x % 2 = 1 := by omega
    simp only [hy, hx1, show ¬ (1 = 0) by decide, ↓reduceIte, atomDual_neg, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      reduceCtorEq, iff_false]
    omega

/-- Vertex count of graph block `t`, capped at `N + 1` for unary extraction. -/
public def blockCard (wList : List ℕ) (N t : ℕ) : ℕ :=
  min (wList.getD (gBase N t) 0) (N + 1)
public theorem blockCard_def (wList : List ℕ) (N t : ℕ) :
    blockCard wList N t = min (wList.getD (gBase N t) 0) (N + 1) := by rfl

/-- Raw binary natural-number label of vertex `v` in graph block `t`. -/
public def blockLbl (wList : List ℕ) (N t v : ℕ) : ℕ :=
  wList.getD (gBase N t + 1 + v) 0
public theorem blockLbl_def (wList : List ℕ) (N t v : ℕ) :
    blockLbl wList N t v = wList.getD (gBase N t + 1 + v) 0 := by rfl

/-- Adjacency bit of vertices `(u, v)` in graph block `t`. -/
public def blockAdj (wList : List ℕ) (N t u v : ℕ) : Bool :=
  decide (wList.getD (gBase N t + 1 + N + u * N + v) 0 = 1)
public theorem blockAdj_def (wList : List ℕ) (N t u v : ℕ) :
    blockAdj wList N t u v = decide (wList.getD (gBase N t + 1 + N + u * N + v) 0 = 1) := by rfl

/-- First unary step parameter at witness base `b` (`u` for `ai↓`, `m` for `p↓`). -/
public def stepP1 (wList : List ℕ) (N b : ℕ) : ℕ := min (wList.getD (b + 1) 0) (N + 1)
public theorem stepP1_def (wList : List ℕ) (N b : ℕ) :
    stepP1 wList N b = min (wList.getD (b + 1) 0) (N + 1) := by rfl

/-- Second unary step parameter at witness base `b` (`v` for `ai↓`). -/
public def stepP2 (wList : List ℕ) (N b : ℕ) : ℕ := min (wList.getD (b + 2) 0) (N + 1)
public theorem stepP2_def (wList : List ℕ) (N b : ℕ) :
    stepP2 wList N b = min (wList.getD (b + 2) 0) (N + 1) := by rfl

/-- Vertex map entry `f(x)` or `σ(x)` at witness base `b`. -/
public def stepMap (wList : List ℕ) (N b x : ℕ) : ℕ := min (wList.getD (b + 3 + x) 0) (N + 1)
public theorem stepMap_def (wList : List ℕ) (N b x : ℕ) :
    stepMap wList N b x = min (wList.getD (b + 3 + x) 0) (N + 1) := by rfl

/-- Vertex role entry `role(x)` at witness base `b`, capped at `2 * N + 1`. -/
public def stepRole (wList : List ℕ) (N b x : ℕ) : ℕ :=
  min (wList.getD (b + 3 + N + x) 0) (2 * N + 1)
public theorem stepRole_def (wList : List ℕ) (N b x : ℕ) :
    stepRole wList N b x = min (wList.getD (b + 3 + N + x) 0) (2 * N + 1) := by rfl

/-- Skeleton adjacency entry `P(i, j)` at witness base `b` (for `p↓`). -/
public def stepPAdj (wList : List ℕ) (N b i j : ℕ) : Bool :=
  decide (wList.getD (b + 3 + 2 * N + i * N + j) 0 = 1)
public theorem stepPAdj_def (wList : List ℕ) (N b i j : ℕ) :
    stepPAdj wList N b i j = decide (wList.getD (b + 3 + 2 * N + i * N + j) 0 = 1) := by rfl

/-! ### 2. Polynomial-Time Primality Test via Iterative Module Closure -/

/-- One round of module closure on `{0, …, m - 1}`. -/
public def primeClosureStep (adj : ℕ → ℕ → Bool) (m : ℕ) (mask : List Bool) : List Bool :=
  (List.range m).map fun w ↦
    mask.getD w false ||
      (List.range m).any fun x ↦
        (List.range m).any fun y ↦
          mask.getD x false && mask.getD y false && !(decide (adj w x = adj w y))

public theorem primeClosureStep_def (adj : ℕ → ℕ → Bool) (m : ℕ) (mask : List Bool) :
    primeClosureStep adj m mask =
      (List.range m).map fun w ↦
        mask.getD w false ||
          (List.range m).any fun x ↦
            (List.range m).any fun y ↦
              mask.getD x false && mask.getD y false && !(decide (adj w x = adj w y)) := by rfl

/-- Initial bitmask `{u, v}` on `{0, …, m - 1}`. -/
public def primeClosureInit (m u v : ℕ) : List Bool :=
  (List.range m).map fun w ↦ decide (w = u) || decide (w = v)

public theorem primeClosureInit_def (m u v : ℕ) :
    primeClosureInit m u v = (List.range m).map fun w ↦ decide (w = u) || decide (w = v) := by rfl

/-- `m`-step iterated module closure of `{u, v}` under `adj`. -/
public def primeClosure (adj : ℕ → ℕ → Bool) (m u v : ℕ) : List Bool :=
  (primeClosureStep adj m)^[m] (primeClosureInit m u v)

public theorem primeClosure_def (adj : ℕ → ℕ → Bool) (m u v : ℕ) :
    primeClosure adj m u v = (primeClosureStep adj m)^[m] (primeClosureInit m u v) := by rfl

/-- Boolean primality check on `{0, …, m - 1}` via module closure of every distinct pair. -/
public def isPrimeB (adj : ℕ → ℕ → Bool) (m : ℕ) : Bool :=
  (List.range m).all fun u ↦
    (List.range m).all fun v ↦
      decide (u = v) || (List.range m).all fun w ↦ (primeClosure adj m u v).getD w false

public theorem isPrimeB_def (adj : ℕ → ℕ → Bool) (m : ℕ) :
    isPrimeB adj m =
      (List.range m).all fun u ↦
        (List.range m).all fun v ↦
          decide (u = v) || (List.range m).all fun w ↦ (primeClosure adj m u v).getD w false := by
  rfl

private lemma primeClosureStep_getD_true_iff (adj : ℕ → ℕ → Bool) (m : ℕ) (mask : List Bool)
    {w : ℕ} (hw : w < m) :
    (primeClosureStep adj m mask).getD w false = true ↔
      mask.getD w false = true ∨
        ∃ x < m, ∃ y < m, mask.getD x false = true ∧ mask.getD y false = true ∧
          adj w x ≠ adj w y := by
  rw [primeClosureStep_def, List.getD_eq_getElem (hn := by simp [hw]), List.getElem_map,
    List.getElem_range]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]

private def maskSet (m : ℕ) (mask : List Bool) : Finset (Fin m) :=
  Finset.univ.filter fun w : Fin m ↦ mask.getD w.1 false = true

private lemma mem_maskSet_iff {m : ℕ} {mask : List Bool} {w : Fin m} :
    w ∈ maskSet m mask ↔ mask.getD w.1 false = true := by simp [maskSet]

private lemma maskSet_subset_step (adj : ℕ → ℕ → Bool) (m : ℕ) (mask : List Bool) :
    maskSet m mask ⊆ maskSet m (primeClosureStep adj m mask) := fun w hw ↦ by
  rw [mem_maskSet_iff] at hw ⊢
  exact (primeClosureStep_getD_true_iff adj m mask w.2).mpr (Or.inl hw)

private lemma maskSet_iter_mono (adj : ℕ → ℕ → Bool) (m : ℕ) (init : List Bool) :
    ∀ k₁ k₂, k₁ ≤ k₂ →
      maskSet m ((primeClosureStep adj m)^[k₁] init) ⊆
        maskSet m ((primeClosureStep adj m)^[k₂] init) := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (maskSet_subset_step adj m _)

private lemma maskSet_step_eq_of_eq (adj : ℕ → ℕ → Bool) (m : ℕ) {mask₁ mask₂ : List Bool}
    (heq : maskSet m mask₁ = maskSet m mask₂) :
    maskSet m (primeClosureStep adj m mask₁) = maskSet m (primeClosureStep adj m mask₂) := by
  ext w
  rw [mem_maskSet_iff, mem_maskSet_iff, primeClosureStep_getD_true_iff adj m mask₁ w.2,
    primeClosureStep_getD_true_iff adj m mask₂ w.2]
  have hmem : ∀ z : Fin m, mask₁.getD z.1 false = true ↔ mask₂.getD z.1 false = true := fun z ↦ by
    rw [← mem_maskSet_iff, ← mem_maskSet_iff, heq]
  constructor
  · rintro (h | ⟨x, hx, y, hy, hmx, hmy, hne⟩)
    · exact Or.inl ((hmem w).mp h)
    · exact Or.inr ⟨x, hx, y, hy, (hmem ⟨x, hx⟩).mp hmx, (hmem ⟨y, hy⟩).mp hmy, hne⟩
  · rintro (h | ⟨x, hx, y, hy, hmx, hmy, hne⟩)
    · exact Or.inl ((hmem w).mpr h)
    · exact Or.inr ⟨x, hx, y, hy, (hmem ⟨x, hx⟩).mpr hmx, (hmem ⟨y, hy⟩).mpr hmy, hne⟩

private lemma maskSet_step_fixpoint (adj : ℕ → ℕ → Bool) (m : ℕ) (init : List Bool)
    {k : ℕ} (hfix : maskSet m ((primeClosureStep adj m)^[k + 1] init) =
      maskSet m ((primeClosureStep adj m)^[k] init)) :
    ∀ j, k ≤ j →
      maskSet m ((primeClosureStep adj m)^[j] init) =
        maskSet m ((primeClosureStep adj m)^[k] init) := by
  intro j hkj
  induction hkj with
  | refl => rfl
  | @step j _ ih =>
    rw [Function.iterate_succ_apply']
    have h1 := maskSet_step_eq_of_eq adj m ih
    rw [← Function.iterate_succ_apply' (primeClosureStep adj m) k init] at h1
    exact h1.trans hfix

private lemma primeClosure_isModule {m : ℕ} (P : SimpleGraph (Fin m)) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin m, P.Adj u v ↔ adj u.1 v.1 = true) (u v : Fin m) :
    P.IsModule (maskSet m (primeClosure adj m u.1 v.1) : Set (Fin m)) := by
  let step := primeClosureStep adj m
  let init := primeClosureInit m u.1 v.1
  have hex : ∃ k < m, maskSet m (step^[k + 1] init) = maskSet m (step^[k] init) := by
    by_contra hno; push Not at hno
    have hcard : ∀ j ≤ m, (maskSet m init).card + j ≤ (maskSet m (step^[j] init)).card := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hss : maskSet m (step^[j] init) ⊂ maskSet m (step^[j + 1] init) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨maskSet_iter_mono adj m init j (j + 1) (Nat.le_succ j), (hno j (by omega)).symm⟩
        have := Finset.card_lt_card hss; have := ih (by omega); omega
    have hu0 : u ∈ maskSet m init := by
      dsimp only [init]
      rw [mem_maskSet_iff, primeClosureInit_def, List.getD_eq_getElem (hn := by simp [u.2]),
        List.getElem_map, List.getElem_range]; simp
    have hpos : 1 ≤ (maskSet m init).card := Finset.one_le_card.mpr ⟨u, hu0⟩
    have hmle := hcard m le_rfl
    have hbound : (maskSet m (step^[m] init)).card ≤ m :=
      le_trans (Finset.card_le_univ _) (by simp)
    omega
  obtain ⟨k, hkm, hfix⟩ := hex
  have heqm : maskSet m (step^[m] init) = maskSet m (step^[k] init) :=
    maskSet_step_fixpoint adj m init hfix m (le_of_lt hkm)
  have hfixm : maskSet m (primeClosureStep adj m (step^[m] init)) = maskSet m (step^[m] init) := by
    have h1 := maskSet_step_eq_of_eq adj m heqm
    change maskSet m (step (step^[m] init)) = maskSet m (step (step^[k] init)) at h1
    rw [← Function.iterate_succ_apply' step k init, hfix, ← heqm] at h1
    exact h1
  rw [SimpleGraph.isModule_iff]
  intro w hw x y hx hy
  rw [Finset.mem_coe, mem_maskSet_iff, primeClosure_def] at hw hx hy
  rw [hadj w x, hadj w y]
  by_contra hne
  have hdiff : adj w.1 x.1 ≠ adj w.1 y.1 := by
    cases h1 : adj w.1 x.1 <;> cases h2 : adj w.1 y.1 <;> simp_all
  have hw' : w ∈ maskSet m (primeClosureStep adj m (step^[m] init)) := by
    rw [mem_maskSet_iff]
    exact (primeClosureStep_getD_true_iff adj m _ w.2).mpr
      (Or.inr ⟨x.1, x.2, y.1, y.2, hx, hy, hdiff⟩)
  rw [hfixm, mem_maskSet_iff] at hw'
  exact hw hw'

private lemma primeClosure_subset_of_isModule {m : ℕ} (P : SimpleGraph (Fin m))
    (adj : ℕ → ℕ → Bool) (hadj : ∀ u v : Fin m, P.Adj u v ↔ adj u.1 v.1 = true)
    {M : Set (Fin m)} (hM : P.IsModule M) {u v : Fin m} (hu : u ∈ M) (hv : v ∈ M) :
    (maskSet m (primeClosure adj m u.1 v.1) : Set (Fin m)) ⊆ M := by
  have hstep : ∀ k, (maskSet m ((primeClosureStep adj m)^[k] (primeClosureInit m u.1 v.1)) :
      Set (Fin m)) ⊆ M := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [Function.iterate_zero_apply, Finset.mem_coe, mem_maskSet_iff, primeClosureInit_def,
        List.getD_eq_getElem (hn := by simp [w.2]), List.getElem_map, List.getElem_range] at hw
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with h | h
      · exact (Fin.ext h) ▸ hu
      · exact (Fin.ext h) ▸ hv
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply', Finset.mem_coe, mem_maskSet_iff,
        primeClosureStep_getD_true_iff adj m _ w.2] at hw
      rcases hw with h | ⟨x, hx, y, hy, hmx, hmy, hne⟩
      · exact ih (by rw [Finset.mem_coe, mem_maskSet_iff]; exact h)
      · by_contra hwM
        have hxM : (⟨x, hx⟩ : Fin m) ∈ M :=
          ih (by rw [Finset.mem_coe, mem_maskSet_iff]; exact hmx)
        have hyM : (⟨y, hy⟩ : Fin m) ∈ M :=
          ih (by rw [Finset.mem_coe, mem_maskSet_iff]; exact hmy)
        have hiff := hM hwM hxM hyM
        rw [hadj w ⟨x, hx⟩, hadj w ⟨y, hy⟩] at hiff
        apply hne; cases h1 : adj w.1 x <;> cases h2 : adj w.1 y <;> simp_all
  exact hstep m

/-- Exact correctness of the iterative module-closure primality checker `isPrimeB`. -/
public theorem isPrimeB_eq_true_iff {m : ℕ} (P : SimpleGraph (Fin m)) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin m, P.Adj u v ↔ adj u.1 v.1 = true) :
    isPrimeB adj m = true ↔ P.IsPrimeGraph := by
  rw [isPrimeB_def, SimpleGraph.isPrimeGraph_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hall M hM
    rw [SimpleGraph.isTrivialModule_iff]
    by_contra hnt; rw [not_or, Set.not_subsingleton_iff] at hnt
    obtain ⟨hMne, u, hu, v, hv, huv⟩ := hnt
    have hsub := primeClosure_subset_of_isModule P adj hadj hM hu hv
    apply hMne; ext w; simp only [Set.mem_univ, iff_true]
    apply hsub; rw [Finset.mem_coe, mem_maskSet_iff]
    rcases hall u.1 u.2 v.1 v.2 with heq | hcov
    · exact absurd (Fin.ext heq) huv
    · exact hcov w.1 w.2
  · intro hprime u hu v hv
    by_cases huv : u = v
    · exact Or.inl huv
    · right; intro w hw
      have hmod := primeClosure_isModule P adj hadj ⟨u, hu⟩ ⟨v, hv⟩
      have hu0 : (⟨u, hu⟩ : Fin m) ∈ maskSet m (primeClosure adj m u v) := by
        rw [primeClosure_def]
        refine maskSet_iter_mono adj m (primeClosureInit m u v) 0 m (Nat.zero_le m) ?_
        rw [Function.iterate_zero_apply, mem_maskSet_iff, primeClosureInit_def,
          List.getD_eq_getElem (hn := by simp [hu]), List.getElem_map, List.getElem_range]; simp
      have hv0 : (⟨v, hv⟩ : Fin m) ∈ maskSet m (primeClosure adj m u v) := by
        rw [primeClosure_def]
        refine maskSet_iter_mono adj m (primeClosureInit m u v) 0 m (Nat.zero_le m) ?_
        rw [Function.iterate_zero_apply, mem_maskSet_iff, primeClosureInit_def,
          List.getD_eq_getElem (hn := by simp [hv]), List.getElem_map, List.getElem_range]; simp
      rcases SimpleGraph.isTrivialModule_iff.mp (hprime hmod) with huniv | hsub
      · have hw' : (⟨w, hw⟩ : Fin m) ∈ (maskSet m (primeClosure adj m u v) : Set (Fin m)) := by
          rw [huniv]; trivial
        exact mem_maskSet_iff.mp (Finset.mem_coe.mp hw')
      · exact absurd (congrArg Fin.val (hsub hu0 hv0)) huv

/-! ### 3. Step Verifiers and Full `GS` Proof Verifier -/

/-- Checks that graph block `t` in `wList` encodes a valid simple graph of cardinality `≤ N`. -/
public def verifyGraphBlockB (wList : List ℕ) (N t : ℕ) : Bool :=
  let n := blockCard wList N t
  decide (n ≤ N) &&
    ((List.range n).all fun u ↦ !(blockAdj wList N t u u)) &&
    ((List.range n).all fun u ↦
      (List.range n).all fun v ↦ decide (blockAdj wList N t u v = blockAdj wList N t v u))

public theorem verifyGraphBlockB_def (wList : List ℕ) (N t : ℕ) :
    verifyGraphBlockB wList N t =
      (let n := blockCard wList N t
       decide (n ≤ N) &&
         ((List.range n).all fun u ↦ !(blockAdj wList N t u u)) &&
         ((List.range n).all fun u ↦
           (List.range n).all fun v ↦
             decide (blockAdj wList N t u v = blockAdj wList N t v u))) := by rfl

/-- Checks that the final graph block `k` in `wList` equals the target graph in `gList`. -/
public def verifyFinalGraphB (gList wList : List ℕ) (N k : ℕ) : Bool :=
  decide (blockCard wList N k = N) &&
    ((List.range N).all fun v ↦ decide (blockLbl wList N k v = gList.getD (1 + v) 0)) &&
    ((List.range N).all fun u ↦
      (List.range N).all fun v ↦
        decide (blockAdj wList N k u v = decide (gList.getD (1 + N + u * N + v) 0 = 1)))

public theorem verifyFinalGraphB_def (gList wList : List ℕ) (N k : ℕ) :
    verifyFinalGraphB gList wList N k =
      (decide (blockCard wList N k = N) &&
        ((List.range N).all fun v ↦ decide (blockLbl wList N k v = gList.getD (1 + v) 0)) &&
        ((List.range N).all fun u ↦
          (List.range N).all fun v ↦
            decide (blockAdj wList N k u v =
              decide (gList.getD (1 + N + u * N + v) 0 = 1)))) := by rfl

/-- Expected adjacency in `H₂` for an `ss↓` step. -/
public def ssdrExpectedAdj (wList : List ℕ) (N t b x y : ℕ) : Bool :=
  let rx := stepRole wList N b x
  let ry := stepRole wList N b y
  if (decide (rx = 1) && decide (ry = 2)) || (decide (rx = 2) && decide (ry = 1)) then false
  else blockAdj wList N t x y

public theorem ssdrExpectedAdj_def (wList : List ℕ) (N t b x y : ℕ) :
    ssdrExpectedAdj wList N t b x y =
      (let rx := stepRole wList N b x
       let ry := stepRole wList N b y
       if (decide (rx = 1) && decide (ry = 2)) || (decide (rx = 2) && decide (ry = 1)) then false
       else blockAdj wList N t x y) := by rfl

/-- Fiber index `0 ≤ i < m` decoded from a nonzero `p↓` role `r ∈ {1, …, 2m}`. -/
public def pdrIdx (m r : ℕ) : ℕ := if r ≤ m then r - 1 else r - (1 + m)

public theorem pdrIdx_def (m r : ℕ) :
    pdrIdx m r = if r ≤ m then r - 1 else r - (1 + m) := by rfl

/-- Expected adjacency in `H₂` for a `p↓` step on vertex roles `rx, ry`. -/
public def pdrExpectedAdj (wList : List ℕ) (N t b m x y : ℕ) : Bool :=
  let rx := stepRole wList N b x
  let ry := stepRole wList N b y
  if decide (rx = 0) || decide (ry = 0) || decide (rx = ry) then blockAdj wList N t x y
  else if !(decide (decide (m < rx) = decide (m < ry))) then false
  else if !(decide (m < rx)) then !(stepPAdj wList N b (pdrIdx m rx) (pdrIdx m ry))
  else stepPAdj wList N b (pdrIdx m rx) (pdrIdx m ry)

public theorem pdrExpectedAdj_def (wList : List ℕ) (N t b m x y : ℕ) :
    pdrExpectedAdj wList N t b m x y =
      (let rx := stepRole wList N b x
       let ry := stepRole wList N b y
       if decide (rx = 0) || decide (ry = 0) || decide (rx = ry) then blockAdj wList N t x y
       else if !(decide (decide (m < rx) = decide (m < ry))) then false
       else if !(decide (m < rx)) then !(stepPAdj wList N b (pdrIdx m rx) (pdrIdx m ry))
       else stepPAdj wList N b (pdrIdx m rx) (pdrIdx m ry)) := by rfl

/-- Verifies a contextual `ai↓` step from graph block `t` to `t + 1` using witness at `b`. -/
public def verifyAidrB (wList : List ℕ) (N t b : ℕ) : Bool :=
  let n₁ := blockCard wList N t; let n₂ := blockCard wList N (t + 1)
  let u := stepP1 wList N b; let v := stepP2 wList N b
  decide (n₂ = n₁ + 2) && decide (u < n₂) && decide (v < n₂) && !(decide (u = v)) &&
    ((List.range n₁).all fun x ↦
      let fx := stepMap wList N b x; decide (fx < n₂) && !(decide (fx = u)) && !(decide (fx =
        v))) &&
    ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
      decide (x = y) || !(decide (stepMap wList N b x = stepMap wList N b y))) &&
    ((List.range n₁).all fun x ↦
      decide (blockLbl wList N (t + 1) (stepMap wList N b x) = blockLbl wList N t x)) &&
    isDualNatB (blockLbl wList N (t + 1) u) (blockLbl wList N (t + 1) v) &&
    ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
      decide (blockAdj wList N (t + 1) (stepMap wList N b x) (stepMap wList N b y) =
        blockAdj wList N t x y)) &&
    !(blockAdj wList N (t + 1) u v) &&
    ((List.range n₁).all fun x ↦
      decide (blockAdj wList N (t + 1) (stepMap wList N b x) u =
        blockAdj wList N (t + 1) (stepMap wList N b x) v))

public theorem verifyAidrB_def (wList : List ℕ) (N t b : ℕ) :
    verifyAidrB wList N t b =
      (let n₁ := blockCard wList N t; let n₂ := blockCard wList N (t + 1)
       let u := stepP1 wList N b; let v := stepP2 wList N b
       decide (n₂ = n₁ + 2) && decide (u < n₂) && decide (v < n₂) && !(decide (u = v)) &&
         ((List.range n₁).all fun x ↦
           let fx := stepMap wList N b x
           decide (fx < n₂) && !(decide (fx = u)) && !(decide (fx = v))) &&
         ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
           decide (x = y) || !(decide (stepMap wList N b x = stepMap wList N b y))) &&
         ((List.range n₁).all fun x ↦
           decide (blockLbl wList N (t + 1) (stepMap wList N b x) = blockLbl wList N t x)) &&
         isDualNatB (blockLbl wList N (t + 1) u) (blockLbl wList N (t + 1) v) &&
         ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
           decide (blockAdj wList N (t + 1) (stepMap wList N b x) (stepMap wList N b y) =
             blockAdj wList N t x y)) &&
         !(blockAdj wList N (t + 1) u v) &&
         ((List.range n₁).all fun x ↦
           decide (blockAdj wList N (t + 1) (stepMap wList N b x) u =
             blockAdj wList N (t + 1) (stepMap wList N b x) v))) := by rfl

/-- Verifies a contextual `ss↓` step from graph block `t` to `t + 1` using witness at `b`. -/
public def verifySsdrB (wList : List ℕ) (N t b : ℕ) : Bool :=
  let n₁ := blockCard wList N t; let n₂ := blockCard wList N (t + 1)
  decide (n₁ = n₂) &&
    ((List.range n₁).all fun x ↦ decide (stepMap wList N b x < n₁)) &&
    ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
      decide (x = y) || !(decide (stepMap wList N b x = stepMap wList N b y))) &&
    ((List.range n₁).all fun x ↦ decide (stepRole wList N b x < 3)) &&
    ((List.range n₁).any fun a ↦ decide (stepRole wList N b a = 2)) &&
    ((List.range n₁).any fun b0 ↦ decide (stepRole wList N b b0 = 1) &&
      (List.range n₁).all fun a ↦ !(decide (stepRole wList N b a =
        2)) || blockAdj wList N t b0 a) &&
    ((List.range n₁).all fun b0 ↦ !(decide (stepRole wList N b b0 = 1)) ||
      (List.range n₁).all fun a1 ↦ !(decide (stepRole wList N b a1 = 2)) ||
        (List.range n₁).all fun a2 ↦ !(decide (stepRole wList N b a2 = 2)) ||
          decide (blockAdj wList N t b0 a1 = blockAdj wList N t b0 a2)) &&
    ((List.range n₁).all fun c ↦ !(decide (stepRole wList N b c = 0)) ||
      (List.range n₁).all fun x ↦ decide (stepRole wList N b x = 0) ||
        (List.range n₁).all fun y ↦ decide (stepRole wList N b y = 0) ||
          decide (blockAdj wList N t c x = blockAdj wList N t c y)) &&
    ((List.range n₁).all fun x ↦
      decide (blockLbl wList N (t + 1) (stepMap wList N b x) = blockLbl wList N t x)) &&
    ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
      decide (blockAdj wList N (t + 1) (stepMap wList N b x) (stepMap wList N b y) =
        ssdrExpectedAdj wList N t b x y))

public theorem verifySsdrB_def (wList : List ℕ) (N t b : ℕ) :
    verifySsdrB wList N t b =
      (let n₁ := blockCard wList N t; let n₂ := blockCard wList N (t + 1)
       decide (n₁ = n₂) &&
         ((List.range n₁).all fun x ↦ decide (stepMap wList N b x < n₁)) &&
         ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
           decide (x = y) || !(decide (stepMap wList N b x = stepMap wList N b y))) &&
         ((List.range n₁).all fun x ↦ decide (stepRole wList N b x < 3)) &&
         ((List.range n₁).any fun a ↦ decide (stepRole wList N b a = 2)) &&
         ((List.range n₁).any fun b0 ↦ decide (stepRole wList N b b0 = 1) &&
           (List.range n₁).all fun a ↦
             !(decide (stepRole wList N b a = 2)) || blockAdj wList N t b0 a) &&
         ((List.range n₁).all fun b0 ↦ !(decide (stepRole wList N b b0 = 1)) ||
           (List.range n₁).all fun a1 ↦ !(decide (stepRole wList N b a1 = 2)) ||
             (List.range n₁).all fun a2 ↦ !(decide (stepRole wList N b a2 = 2)) ||
               decide (blockAdj wList N t b0 a1 = blockAdj wList N t b0 a2)) &&
         ((List.range n₁).all fun c ↦ !(decide (stepRole wList N b c = 0)) ||
           (List.range n₁).all fun x ↦ decide (stepRole wList N b x = 0) ||
             (List.range n₁).all fun y ↦ decide (stepRole wList N b y = 0) ||
               decide (blockAdj wList N t c x = blockAdj wList N t c y)) &&
         ((List.range n₁).all fun x ↦
           decide (blockLbl wList N (t + 1) (stepMap wList N b x) = blockLbl wList N t x)) &&
         ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
           decide (blockAdj wList N (t + 1) (stepMap wList N b x) (stepMap wList N b y) =
             ssdrExpectedAdj wList N t b x y))) := by rfl

/-- Verifies a contextual `p↓` step from graph block `t` to `t + 1` using witness at `b`. -/
public def verifyPdrB (wList : List ℕ) (N t b : ℕ) : Bool :=
  let n₁ := blockCard wList N t; let n₂ := blockCard wList N (t + 1)
  let m := stepP1 wList N b
  decide (n₁ = n₂) && decide (4 ≤ m) && decide (m ≤ n₁) &&
    ((List.range m).all fun i ↦ !(stepPAdj wList N b i i)) &&
    ((List.range m).all fun i ↦ (List.range m).all fun j ↦
      decide (stepPAdj wList N b i j = stepPAdj wList N b j i)) &&
    isPrimeB (stepPAdj wList N b) m &&
    ((List.range n₁).all fun x ↦ decide (stepMap wList N b x < n₁)) &&
    ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
      decide (x = y) || !(decide (stepMap wList N b x = stepMap wList N b y))) &&
    ((List.range n₁).all fun x ↦ decide (stepRole wList N b x < 1 + 2 * m)) &&
    ((List.range m).all fun i ↦
      (List.range n₁).any fun x ↦ decide (stepRole wList N b x = 1 + i)) &&
    ((List.range n₁).all fun c ↦ !(decide (stepRole wList N b c = 0)) ||
      (List.range n₁).all fun x ↦ decide (stepRole wList N b x = 0) ||
        (List.range n₁).all fun y ↦ decide (stepRole wList N b y = 0) ||
          decide (blockAdj wList N t c x = blockAdj wList N t c y)) &&
    ((List.range n₁).all fun x ↦
      decide (blockLbl wList N (t + 1) (stepMap wList N b x) = blockLbl wList N t x)) &&
    ((List.range n₁).all fun x ↦ decide (stepRole wList N b x = 0) ||
      (List.range n₁).all fun y ↦ decide (stepRole wList N b y = 0) ||
        let rx := stepRole wList N b x; let ry := stepRole wList N b y
        (decide (pdrIdx m rx = pdrIdx m ry) || blockAdj wList N t x y) &&
          (!(decide (pdrIdx m rx = pdrIdx m ry)) ||
            decide (decide (m < rx) = decide (m < ry)) || !(blockAdj wList N t x y))) &&
    ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
      decide (blockAdj wList N (t + 1) (stepMap wList N b x) (stepMap wList N b y) =
        pdrExpectedAdj wList N t b m x y))

public theorem verifyPdrB_def (wList : List ℕ) (N t b : ℕ) :
    verifyPdrB wList N t b =
      (let n₁ := blockCard wList N t; let n₂ := blockCard wList N (t + 1)
       let m := stepP1 wList N b
       decide (n₁ = n₂) && decide (4 ≤ m) && decide (m ≤ n₁) &&
         ((List.range m).all fun i ↦ !(stepPAdj wList N b i i)) &&
         ((List.range m).all fun i ↦ (List.range m).all fun j ↦
           decide (stepPAdj wList N b i j = stepPAdj wList N b j i)) &&
         isPrimeB (stepPAdj wList N b) m &&
         ((List.range n₁).all fun x ↦ decide (stepMap wList N b x < n₁)) &&
         ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
           decide (x = y) || !(decide (stepMap wList N b x = stepMap wList N b y))) &&
         ((List.range n₁).all fun x ↦ decide (stepRole wList N b x < 1 + 2 * m)) &&
         ((List.range m).all fun i ↦
           (List.range n₁).any fun x ↦ decide (stepRole wList N b x = 1 + i)) &&
         ((List.range n₁).all fun c ↦ !(decide (stepRole wList N b c = 0)) ||
           (List.range n₁).all fun x ↦ decide (stepRole wList N b x = 0) ||
             (List.range n₁).all fun y ↦ decide (stepRole wList N b y = 0) ||
               decide (blockAdj wList N t c x = blockAdj wList N t c y)) &&
         ((List.range n₁).all fun x ↦
           decide (blockLbl wList N (t + 1) (stepMap wList N b x) = blockLbl wList N t x)) &&
         ((List.range n₁).all fun x ↦ decide (stepRole wList N b x = 0) ||
           (List.range n₁).all fun y ↦ decide (stepRole wList N b y = 0) ||
             let rx := stepRole wList N b x; let ry := stepRole wList N b y
             (decide (pdrIdx m rx = pdrIdx m ry) || blockAdj wList N t x y) &&
               (!(decide (pdrIdx m rx = pdrIdx m ry)) ||
                 decide (decide (m < rx) = decide (m < ry)) || !(blockAdj wList N t x y))) &&
         ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
           decide (blockAdj wList N (t + 1) (stepMap wList N b x) (stepMap wList N b y) =
             pdrExpectedAdj wList N t b m x y))) := by rfl

/-- Dispatches step verification at index `t < k` according to rule tag `0/1/2`. -/
public def verifyStepB (wList : List ℕ) (N k t : ℕ) : Bool :=
  let b := wBase N k t
  let tag := min (wList.getD b 0) 3
  if tag = 0 then verifyAidrB wList N t b
  else if tag = 1 then verifySsdrB wList N t b
  else if tag = 2 then verifyPdrB wList N t b
  else false

public theorem verifyStepB_def (wList : List ℕ) (N k t : ℕ) :
    verifyStepB wList N k t =
      (let b := wBase N k t; let tag := min (wList.getD b 0) 3
       if tag = 0 then verifyAidrB wList N t b
       else if tag = 1 then verifySsdrB wList N t b
       else if tag = 2 then verifyPdrB wList N t b
       else false) := by rfl

/-- Full NP proof verifier for `GS` provability on `graphToNatList`-encoded graphs and flat
`List ℕ` certificates. -/
public def verifyGSProof (gList wList : List ℕ) : Bool :=
  let N := min (gList.getD 0 0) gList.length
  if N = 0 then true
  else
    let k := min (wList.getD 0 0) wList.length
    decide (1 ≤ k) &&
      ((List.range (k + 1)).all fun t ↦ verifyGraphBlockB wList N t) &&
      decide (blockCard wList N 0 = 0) &&
      verifyFinalGraphB gList wList N k &&
      ((List.range k).all fun t ↦ verifyStepB wList N k t)

public theorem verifyGSProof_def (gList wList : List ℕ) :
    verifyGSProof gList wList =
      (let N := min (gList.getD 0 0) gList.length
       if N = 0 then true
       else
         let k := min (wList.getD 0 0) wList.length
         decide (1 ≤ k) &&
           ((List.range (k + 1)).all fun t ↦ verifyGraphBlockB wList N t) &&
           decide (blockCard wList N 0 = 0) &&
           verifyFinalGraphB gList wList N k &&
           ((List.range k).all fun t ↦ verifyStepB wList N k t)) := by rfl

/-! ### 4. Shared Arithmetic / Lookup Helpers and Soundness of `verifyGSProof` -/

public theorem pdrIdx_M {m i : ℕ} (hi : i < m) : pdrIdx m (1 + i) = i := by
  rw [pdrIdx_def]; have h : 1 + i ≤ m := by omega
  simp [h]

public theorem pdrIdx_N (m i : ℕ) : pdrIdx m (1 + m + i) = i := by
  rw [pdrIdx_def]; have h : ¬ (1 + m + i ≤ m) := by omega
  simp [h]

public theorem pdrExpectedAdj_zero_left {wList : List ℕ} {N t b m x y : ℕ}
    (hx : stepRole wList N b x = 0) :
    pdrExpectedAdj wList N t b m x y = blockAdj wList N t x y := by
  rw [pdrExpectedAdj_def]; simp [hx]

public theorem pdrExpectedAdj_zero_right {wList : List ℕ} {N t b m x y : ℕ}
    (hy : stepRole wList N b y = 0) :
    pdrExpectedAdj wList N t b m x y = blockAdj wList N t x y := by
  rw [pdrExpectedAdj_def]; simp [hy]

public theorem pdrExpectedAdj_same {wList : List ℕ} {N t b m x y : ℕ}
    (hxy : stepRole wList N b x = stepRole wList N b y) :
    pdrExpectedAdj wList N t b m x y = blockAdj wList N t x y := by
  rw [pdrExpectedAdj_def]; simp [hxy]

public theorem pdrExpectedAdj_MM {wList : List ℕ} {N t b m x y i j : ℕ}
    (hi : i < m) (hj : j < m) (hij : i ≠ j)
    (hx : stepRole wList N b x = 1 + i) (hy : stepRole wList N b y = 1 + j) :
    pdrExpectedAdj wList N t b m x y = !(stepPAdj wList N b i j) := by
  rw [pdrExpectedAdj_def, hx, hy]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, decide_false, Bool.or_false,
    show ¬ (1 + i = 1 + j) by omega, ↓reduceIte, show ¬ (m < 1 + i) by omega,
    show ¬ (m < 1 + j) by omega, decide_true, Bool.not_true, Bool.false_eq_true, Bool.not_false,
    pdrIdx_M hi, pdrIdx_M hj]

public theorem pdrExpectedAdj_NN {wList : List ℕ} {N t b m x y i j : ℕ}
    (hij : i ≠ j)
    (hx : stepRole wList N b x = 1 + m + i) (hy : stepRole wList N b y = 1 + m + j) :
    pdrExpectedAdj wList N t b m x y = stepPAdj wList N b i j := by
  rw [pdrExpectedAdj_def, hx, hy]
  simp only [show ¬ (1 + m + i = 0) by omega, show ¬ (1 + m + j = 0) by omega,
    show ¬ (1 + m + i = 1 + m + j) by omega, decide_false, Bool.or_false, ↓reduceIte,
    show m < 1 + m + i by omega, show m < 1 + m + j by omega, decide_true,
    Bool.not_true, Bool.false_eq_true, pdrIdx_N m i, pdrIdx_N m j]

public theorem pdrExpectedAdj_MN {wList : List ℕ} {N t b m x y i j : ℕ}
    (hi : i < m) (hx : stepRole wList N b x = 1 + i) (hy : stepRole wList N b y = 1 + m + j) :
    pdrExpectedAdj wList N t b m x y = false := by
  rw [pdrExpectedAdj_def, hx, hy]
  simp [show ¬ (1 + i = 1 + m + j) by omega, show ¬ (m < 1 + i) by omega,
    show m < 1 + m + j by omega]

public theorem pdrExpectedAdj_NM {wList : List ℕ} {N t b m x y i j : ℕ}
    (hj : j < m) (hx : stepRole wList N b x = 1 + m + i) (hy : stepRole wList N b y = 1 + j) :
    pdrExpectedAdj wList N t b m x y = false := by
  rw [pdrExpectedAdj_def, hx, hy]
  simp [show ¬ (1 + m + i = 1 + j) by omega, show m < 1 + m + i by omega,
    show ¬ (m < 1 + j) by omega]

public theorem graphToNatList_length (G : Graph) :
    (graphToNatList G).length = 1 + G.card + G.card * G.card := by
  simp only [graphToNatList_def, List.length_cons, List.length_append, List.length_ofFn]; omega

public theorem graphToNatList_min_zero (G : Graph) :
    min ((graphToNatList G).getD 0 0) (graphToNatList G).length = G.card := by
  have h0 : (graphToNatList G).getD 0 0 = G.card := by simp [graphToNatList_def]
  rw [h0, graphToNatList_length]; omega

private lemma list_getD_congr {L : List ℕ} {i j : ℕ} (h : i = j) : L.getD i 0 = L.getD j 0 := by
  rw [h]

public theorem graphToNatList_getD_lbl (G : Graph) (v : Fin G.card) :
    (graphToNatList G).getD (1 + v.1) 0 = atomToNat (G.label v) := by
  rw [list_getD_congr (show 1 + v.1 = v.1 + 1 by omega)]
  have hlt : v.1 + 1 < (graphToNatList G).length := by rw [graphToNatList_length]; omega
  rw [List.getD_eq_getElem (hn := hlt)]
  simp only [graphToNatList_def, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [v.2])]; simp

public theorem graphToNatList_getD_adj (G : Graph) (u v : Fin G.card) :
    decide ((graphToNatList G).getD (1 + G.card + u.1 * G.card + v.1) 0 = 1) = true ↔
      G.graph.Adj u v := by
  have hpos : 0 < G.card := Nat.zero_lt_of_lt u.2
  have hp : u.1 * G.card + v.1 < G.card * G.card := by
    calc u.1 * G.card + v.1 < u.1 * G.card + G.card := Nat.add_lt_add_left v.2 _
      _ = (u.1 + 1) * G.card := by rw [Nat.succ_mul]
      _ ≤ G.card * G.card := Nat.mul_le_mul_right G.card u.2
  rw [list_getD_congr (show 1 + G.card + u.1 * G.card + v.1 =
    (G.card + (u.1 * G.card + v.1)) + 1 by omega)]
  have hlt : (G.card + (u.1 * G.card + v.1)) + 1 < (graphToNatList G).length := by
    rw [graphToNatList_length]; omega
  rw [List.getD_eq_getElem (hn := hlt)]
  simp only [graphToNatList_def, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn]
  have hdiv : (⟨(u.1 * G.card + v.1) / G.card, Nat.div_lt_of_lt_mul hp⟩ : Fin G.card) = u :=
    Fin.ext (by
      change (u.1 * G.card + v.1) / G.card = u.1
      rw [mul_comm u.1 G.card, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, add_zero])
  have hmod : (⟨(u.1 * G.card + v.1) % G.card,
      Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp))⟩ : Fin G.card) = v :=
    Fin.ext (by
      change (u.1 * G.card + v.1) % G.card = v.1
      rw [mul_comm u.1 G.card, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2])
  rw [hdiv, hmod]
  classical
  by_cases hadj : G.graph.Adj u v
  · simp [hadj]
  · simp [hadj]

private def simpleGraphOfBool (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hirr : ∀ u < n, adj u u = false) (hsym : ∀ u < n, ∀ v < n, adj u v = adj v u) :
    SimpleGraph (Fin n) where
  Adj u v := adj u.1 v.1 = true
  symm := ⟨fun u v h ↦ by rw [← hsym u.1 u.2 v.1 v.2]; exact h⟩
  loopless := ⟨fun u h ↦ by rw [hirr u.1 u.2] at h; cases h⟩

private def decodeBlockGraph (wList : List ℕ) (N t : ℕ)
    (hv : verifyGraphBlockB wList N t = true) : Graph :=
  let n := blockCard wList N t
  have hspec : (∀ u < n, blockAdj wList N t u u = false) ∧
      (∀ u < n, ∀ v < n, blockAdj wList N t u v = blockAdj wList N t v u) := by
    rw [verifyGraphBlockB_def] at hv
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      decide_eq_true_eq] at hv
    exact ⟨hv.1.2, hv.2⟩
  { card := n
    toLabeledGraph :=
      { graph := simpleGraphOfBool n (blockAdj wList N t) hspec.1 hspec.2
        label := fun u ↦ natToAtom (blockLbl wList N t u.1) } }

private lemma verifyAidrB_sound (wList : List ℕ) (N t b : ℕ)
    (hv1 : verifyGraphBlockB wList N t = true) (hv2 : verifyGraphBlockB wList N (t + 1) = true)
    (hstep : verifyAidrB wList N t b = true) :
    SeqStep GS (decodeBlockGraph wList N t hv1) (decodeBlockGraph wList N (t + 1) hv2) := by
  let H₁ := decodeBlockGraph wList N t hv1
  let H₂ := decodeBlockGraph wList N (t + 1) hv2
  let n₁ := blockCard wList N t; let n₂ := blockCard wList N (t + 1)
  let uVal := stepP1 wList N b; let vVal := stepP2 wList N b
  rw [verifyAidrB_def] at hstep
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not] at hstep
  rcases hstep with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, huLt⟩, hvLt⟩, huvNe⟩, hfRng⟩, hfInj⟩, hfLbl⟩, hDual⟩, hfAdj⟩, hNotAdjUV⟩, hMod⟩
  let u : Fin H₂.card := ⟨uVal, huLt⟩; let v : Fin H₂.card := ⟨vVal, hvLt⟩
  let f : Fin H₁.card → Fin H₂.card := fun x ↦ ⟨stepMap wList N b x.1, (hfRng x.1 x.2).1.1⟩
  let a : Atom := H₂.label v
  have huLbl : H₂.label u = atomDual a := (isDualNatB_eq_true_iff _ _).mp hDual
  let R : Set (Fin H₁.card) := {x | H₂.graph.Adj (f x) u}
  let pairG := parGraph (atomGraph (atomDual a)) (atomGraph a)
  let gFun : Fin H₁.card ⊕ (Fin 1 ⊕ Fin 1) → Fin H₂.card := fun
    | .inl x => f x | .inr (.inl _) => u | .inr (.inr _) => v
  have hgInj : Function.Injective gFun := by
    intro p q hpq
    rcases p with x | (⟨i, _⟩ | ⟨i, _⟩) <;> rcases q with y | (⟨j, _⟩ | ⟨j, _⟩)
    · exact congrArg Sum.inl (Fin.ext ((hfInj x.1 x.2 y.1 y.2).resolve_right
        fun h ↦ h (congrArg Fin.val hpq)))
    · exact absurd (congrArg Fin.val hpq) (hfRng x.1 x.2).1.2
    · exact absurd (congrArg Fin.val hpq) (hfRng x.1 x.2).2
    · exact absurd (congrArg Fin.val hpq).symm (hfRng y.1 y.2).1.2
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim _ _)
    · exact absurd (congrArg Fin.val hpq) huvNe
    · exact absurd (congrArg Fin.val hpq).symm (hfRng y.1 y.2).2
    · exact absurd (congrArg Fin.val hpq).symm huvNe
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim _ _)
  let eqv := Equiv.ofBijective gFun
    ((Fintype.bijective_iff_injective_and_card gFun).mpr
      ⟨hgInj, by simp only [Fintype.card_sum, Fintype.card_fin]; exact hn2.symm⟩)
  let pairToSum := SimpleGraph.FinVertexLabeledGraph.parIso (atomGraph (atomDual a)) (atomGraph a)
  let ePlug := (SimpleGraph.FinVertexLabeledGraph.plugIso H₁ R pairG).trans
    (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _) pairToSum
      (fun _ ↦ Iff.rfl))
  let eMid : ((H₁.toLabeledGraph.plug R
      ((atomGraph (atomDual a)).toLabeledGraph.par (atomGraph a).toLabeledGraph))).Iso
      H₂.toLabeledGraph :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {p q} ↦ by
        change H₂.graph.Adj (gFun p) (gFun q) ↔ _
        rcases p with x | (i | i) <;> rcases q with y | (j | j)
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          exact iff_of_eq (congrArg (· = true) (hfAdj x.1 x.2 y.1 y.2))
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]; rfl
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          exact iff_of_eq (congrArg (· = true) (hMod x.1 x.2).symm)
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]; exact H₂.graph.adj_comm u (f y)
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.par_adj_inl]
          have h1 : ¬ H₂.graph.Adj u u := H₂.graph.irrefl
          have h2 : ¬ (atomGraph (atomDual a)).graph.Adj i j := by
            rw [SimpleGraph.FinVertexLabeledGraph.single_graph]; exact id
          exact iff_of_false h1 h2
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr]
          refine iff_of_false ?_ (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
          intro h; change blockAdj wList N (t + 1) uVal vVal = true at h
          rw [hNotAdjUV] at h; cases h
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl, H₂.graph.adj_comm]
          exact iff_of_eq (congrArg (· = true) (hMod y.1 y.2).symm)
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr]
          refine iff_of_false ?_ (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
          intro h; have huv := (H₂.graph.adj_comm v u).mp h
          change blockAdj wList N (t + 1) uVal vVal = true at huv
          rw [hNotAdjUV] at huv; cases huv
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.par_adj_inr]
          have h1 : ¬ H₂.graph.Adj v v := H₂.graph.irrefl
          have h2 : ¬ (atomGraph a).graph.Adj i j := by
            rw [SimpleGraph.FinVertexLabeledGraph.single_graph]; exact id
          exact iff_of_false h1 h2)
      (fun p ↦ by
        change H₂.label (gFun p) = _
        rcases p with x | (i | i)
        · rw [SimpleGraph.LabeledGraph.plug_label_inl]
          exact congrArg natToAtom (hfLbl x.1 x.2)
        · rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inl]
          exact huLbl
        · rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inr]; rfl)
  exact ⟨H₁, R, unitGraph, pairG, aidr, by simp [GS_eq], aidr_iff.mpr ⟨a, rfl, rfl⟩,
    ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty H₁ R).symm⟩, ⟨(ePlug.trans eMid).symm⟩⟩

private lemma verifySsdrB_sound (wList : List ℕ) (N t b : ℕ)
    (hv1 : verifyGraphBlockB wList N t = true) (hv2 : verifyGraphBlockB wList N (t + 1) = true)
    (hstep : verifySsdrB wList N t b = true) :
    SeqStep GS (decodeBlockGraph wList N t hv1) (decodeBlockGraph wList N (t + 1) hv2) := by
  let H₁ := decodeBlockGraph wList N t hv1; let H₂ := decodeBlockGraph wList N (t + 1) hv2
  rw [verifySsdrB_def] at hstep
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not] at hstep
  rcases hstep with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnEq, hSigRng⟩, hSigInj⟩, hRoleLt⟩, ⟨a0, ha0Lt, ha0Role⟩⟩,
      ⟨b0, hb0Lt, hb0Role, hb0Adj⟩⟩, hModA⟩, hModC⟩, hSigLbl⟩, hSigAdj⟩
  let role : Fin H₁.card → ℕ := fun x ↦ stepRole wList N b x.1
  let C := H₁.induce {x : Fin H₁.card | role x = 0}
  let B := H₁.induce {x : Fin H₁.card | role x = 1}
  let A := H₁.induce {x : Fin H₁.card | role x = 2}
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 0}
  let eB := SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 1}
  let eA := SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 2}
  let R : Set (Fin C.card) := {c | ∀ x : Fin H₁.card, role x ≠ 0 → H₁.graph.Adj (eC c).1 x}
  let S : Set (Fin B.card) := {v | ∀ a : Fin H₁.card, role a = 2 → H₁.graph.Adj (eB v).1 a}
  have hApos : 0 < A.card := Nat.zero_lt_of_lt (eA.symm ⟨⟨a0, ha0Lt⟩, ha0Role⟩).2
  have hSne : S.Nonempty := ⟨eB.symm ⟨⟨b0, hb0Lt⟩, hb0Role⟩, fun a ha ↦ by
    have hval : (eB (eB.symm ⟨⟨b0, hb0Lt⟩, hb0Role⟩)).1 = ⟨b0, hb0Lt⟩ :=
      congrArg Subtype.val (eB.apply_symm_apply _)
    rw [hval]; exact (hb0Adj a.1 a.2).resolve_left (fun h ↦ h ha)⟩
  have hR_iff : ∀ (c : Fin C.card) (x : Fin H₁.card), role x ≠ 0 →
      (c ∈ R ↔ H₁.graph.Adj (eC c).1 x) := fun c x hx ↦
    ⟨fun hc ↦ hc x hx, fun hcx y hy ↦ by
      have heq := (((hModC (eC c).1.1 (eC c).1.2).resolve_left (fun h ↦ h (eC c).2)
        x.1 x.2).resolve_left hx y.1 y.2).resolve_left hy
      change blockAdj wList N t (eC c).1.1 y.1 = true; rw [← heq]; exact hcx⟩
  have hS_iff : ∀ (v : Fin B.card) (a : Fin H₁.card), role a = 2 →
      (v ∈ S ↔ H₁.graph.Adj (eB v).1 a) := fun v a ha ↦
    ⟨fun hv ↦ hv a ha, fun hva a' ha' ↦ by
      have heq := (((hModA (eB v).1.1 (eB v).1.2).resolve_left (fun h ↦ h (eB v).2)
        a.1 a.2).resolve_left (fun h ↦ h ha) a'.1 a'.2).resolve_left (fun h ↦ h ha')
      change blockAdj wList N t (eB v).1.1 a'.1 = true; rw [← heq]; exact hva⟩
  let decFun : Fin C.card ⊕ (Fin B.card ⊕ Fin A.card) → Fin H₁.card := fun
    | .inl c => (eC c).1 | .inr (.inl v) => (eB v).1 | .inr (.inr a) => (eA a).1
  let encFun : Fin H₁.card → Fin C.card ⊕ (Fin B.card ⊕ Fin A.card) := fun x ↦
    if h0 : role x = 0 then .inl (eC.symm ⟨x, h0⟩)
    else if h1 : role x = 1 then .inr (.inl (eB.symm ⟨x, h1⟩))
    else .inr (.inr (eA.symm ⟨x, by
      have hlt : role x < 3 := hRoleLt x.1 x.2
      change role x = 2; omega⟩))
  let eqv1 : Fin C.card ⊕ (Fin B.card ⊕ Fin A.card) ≃ Fin H₁.card :=
    { toFun := decFun, invFun := encFun
      left_inv := fun p ↦ by
        rcases p with c | (v | a)
        · have hc : role (eC c).1 = 0 := (eC c).2
          dsimp only [decFun, encFun]
          simp only [hc, ↓reduceDIte]
          exact congrArg Sum.inl (eC.symm_apply_apply c)
        · have hv : role (eB v).1 = 1 := (eB v).2
          dsimp only [decFun, encFun]
          simp only [hv, one_ne_zero, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inl) (eB.symm_apply_apply v)
        · have ha : role (eA a).1 = 2 := (eA a).2
          dsimp only [decFun, encFun]
          simp only [ha, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inr) (eA.symm_apply_apply a)
      right_inv := fun x ↦ by
        dsimp only [encFun]; split_ifs with h0 h1
        · exact congrArg Subtype.val (eC.apply_symm_apply ⟨x, h0⟩)
        · exact congrArg Subtype.val (eB.apply_symm_apply ⟨x, h1⟩)
        · exact congrArg Subtype.val (eA.apply_symm_apply _) }
  let ePlug1 := (SimpleGraph.FinVertexLabeledGraph.plugIso C R (contextPlug B S A)).trans
    (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _)
      (SimpleGraph.FinVertexLabeledGraph.plugIso B S A) (fun _ ↦ Iff.rfl))
  let eMid1 : (C.toLabeledGraph.plug R (B.toLabeledGraph.plug S A.toLabeledGraph)).Iso
      H₁.toLabeledGraph :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv1
      (fun {p q} ↦ by
        change H₁.graph.Adj (decFun p) (decFun q) ↔ _
        rcases p with c₁ | (v₁ | a₁) <;> rcases q with c₂ | (v₂ | a₂)
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact eC.map_adj_iff.symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          have hv : role (eB v₂).1 = 1 := (eB v₂).2
          exact (hR_iff c₁ (eB v₂).1 (by omega)).symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          have ha : role (eA a₂).1 = 2 := (eA a₂).2
          exact (hR_iff c₁ (eA a₂).1 (by omega)).symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl, H₁.graph.adj_comm]
          have hv : role (eB v₁).1 = 1 := (eB v₁).2
          exact (hR_iff c₂ (eB v₁).1 (by omega)).symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          exact eB.map_adj_iff.symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          exact (hS_iff v₁ (eA a₂).1 (eA a₂).2).symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl, H₁.graph.adj_comm]
          have ha : role (eA a₁).1 = 2 := (eA a₁).2
          exact (hR_iff c₂ (eA a₁).1 (by omega)).symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            H₁.graph.adj_comm]
          exact (hS_iff v₂ (eA a₁).1 (eA a₁).2).symm
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
          exact eA.map_adj_iff.symm)
      (fun p ↦ by
        change H₁.label (decFun p) = _
        rcases p with c | (v | a)
        · rw [SimpleGraph.LabeledGraph.plug_label_inl]; exact (eC.map_label c).symm
        · rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.plug_label_inl]
          exact (eB.map_label v).symm
        · rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.plug_label_inr]
          exact (eA.map_label a).symm)
  let sigFun : Fin H₁.card → Fin H₂.card := fun x ↦
    ⟨stepMap wList N b x.1, (by
      change stepMap wList N b x.1 < blockCard wList N (t + 1)
      rw [← hnEq]
      exact hSigRng x.1 x.2)⟩
  let sigEqv := Equiv.ofBijective sigFun
    ((Fintype.bijective_iff_injective_and_card sigFun).mpr
      ⟨fun x y h ↦ Fin.ext ((hSigInj x.1 x.2 y.1 y.2).resolve_right fun hne ↦
        hne (congrArg Fin.val h)), by simp only [Fintype.card_fin]; exact hnEq⟩)
  let ePlug2 := (SimpleGraph.FinVertexLabeledGraph.plugIso C R (parGraph B A)).trans
    (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _)
      (SimpleGraph.FinVertexLabeledGraph.parIso B A) (fun _ ↦ Iff.rfl))
  have hadj2 : ∀ x y : Fin H₁.card,
      H₂.graph.Adj (sigFun x) (sigFun y) ↔
        if (role x = 1 ∧ role y = 2) ∨ (role x = 2 ∧ role y = 1) then False
        else H₁.graph.Adj x y := fun x y ↦ by
    change blockAdj wList N (t + 1) (stepMap wList N b x.1) (stepMap wList N b y.1) = true ↔ _
    rw [hSigAdj x.1 x.2 y.1 y.2, ssdrExpectedAdj_def]
    by_cases hc : (role x = 1 ∧ role y = 2) ∨ (role x = 2 ∧ role y = 1)
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [role, h1, h2]
    · have hne : ¬ ((role x = 1 ∧ role y = 2) ∨ (role x = 2 ∧ role y = 1)) := hc
      change (if (decide (role x = 1) && decide (role y = 2)) ||
          (decide (role x = 2) && decide (role y = 1)) then false
        else blockAdj wList N t x.1 y.1) = true ↔ _
      have hb : ((decide (role x = 1) && decide (role y = 2)) ||
          (decide (role x = 2) && decide (role y = 1))) = false := by
        cases h : ((decide (role x = 1) && decide (role y = 2)) ||
            (decide (role x = 2) && decide (role y = 1)))
        · rfl
        · exfalso; apply hne; simp_all
      simp only [hb, hne, Bool.false_eq_true, ↓reduceIte]; rfl
  have hC : ∀ c, role (eC c).1 = 0 := fun c ↦ (eC c).2
  have hB : ∀ v, role (eB v).1 = 1 := fun v ↦ (eB v).2
  have hA : ∀ a, role (eA a).1 = 2 := fun a ↦ (eA a).2
  let eMid2 : (C.toLabeledGraph.plug R (B.toLabeledGraph.par A.toLabeledGraph)).Iso
      H₂.toLabeledGraph :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (eqv1.trans sigEqv)
      (fun {p q} ↦ by
        change H₂.graph.Adj (sigFun (decFun p)) (sigFun (decFun q)) ↔ _
        rw [hadj2 (decFun p) (decFun q)]
        rcases p with c₁ | (v₁ | a₁) <;> rcases q with c₂ | (v₂ | a₂)
        · simp only [decFun, hC, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          norm_num; exact eC.map_adj_iff.symm
        · simp only [decFun, hC, hB, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          norm_num; exact (hR_iff c₁ _ (by rw [hB]; decide)).symm
        · simp only [decFun, hC, hA, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          norm_num; exact (hR_iff c₁ _ (by rw [hA]; decide)).symm
        · simp only [decFun, hB, hC, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          norm_num; rw [H₁.graph.adj_comm]; exact (hR_iff c₂ _ (by rw [hB]; decide)).symm
        · simp only [decFun, hB, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.par_adj_inl]; norm_num; exact eB.map_adj_iff.symm
        · simp only [decFun, hB, hA, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.not_par_adj_inl_inr, and_self, true_or, ↓reduceIte]
        · simp only [decFun, hA, hC, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          norm_num; rw [H₁.graph.adj_comm]; exact (hR_iff c₂ _ (by rw [hA]; decide)).symm
        · simp only [decFun, hA, hB, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.not_par_adj_inr_inl, and_self, or_true, ↓reduceIte]
        · simp only [decFun, hA, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.par_adj_inr]; norm_num; exact eA.map_adj_iff.symm)
      (fun p ↦ by
        change H₂.label (sigFun (decFun p)) = _
        have hlbl : H₂.label (sigFun (decFun p)) = H₁.label (decFun p) :=
          congrArg natToAtom (hSigLbl (decFun p).1 (decFun p).2)
        rw [hlbl]
        rcases p with c | (v | a)
        · rw [SimpleGraph.LabeledGraph.plug_label_inl]; exact (eC.map_label c).symm
        · rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inl]
          exact (eB.map_label v).symm
        · rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inr]
          exact (eA.map_label a).symm)
  exact ⟨C, R, contextPlug B S A, parGraph B A, ssdr, by simp [GS_eq],
    ssdr_iff.mpr ⟨B, S, A, hSne, hApos, rfl, rfl⟩,
    ⟨(ePlug1.trans eMid1).symm⟩, ⟨(ePlug2.trans eMid2).symm⟩⟩

private noncomputable def pdrRoleEquiv (H₁ : Graph) (m : ℕ) (role : Fin H₁.card → ℕ)
    (hRoleLt : ∀ x : Fin H₁.card, role x < 1 + 2 * m) :
    let C := H₁.induce {x : Fin H₁.card | role x = 0}
    let M : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + i.1}
    let N_f : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + m + i.1}
    (Fin C.card ⊕ ((i : Fin m) × (Fin (M i).card ⊕ Fin (N_f i).card))) ≃ Fin H₁.card :=
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 0}
  let eM := fun i : Fin m ↦ SimpleGraph.FinVertexLabeledGraph.induceIso H₁
    {x : Fin H₁.card | role x = 1 + i.1}
  let eN := fun i : Fin m ↦ SimpleGraph.FinVertexLabeledGraph.induceIso H₁
    {x : Fin H₁.card | role x = 1 + m + i.1}
  { toFun := fun
      | .inl c => (eC c).1 | .inr ⟨i, .inl u⟩ => (eM i u).1 | .inr ⟨i, .inr v⟩ => (eN i v).1
    invFun := fun x ↦
      if h0 : role x = 0 then .inl (eC.symm ⟨x, h0⟩)
      else if hle : role x ≤ m then
        let i : Fin m := ⟨role x - 1, by omega⟩
        .inr ⟨i, .inl ((eM i).symm ⟨x, by dsimp [i]; omega⟩)⟩
      else
        let i : Fin m := ⟨role x - (1 + m), by have := hRoleLt x; omega⟩
        .inr ⟨i, .inr ((eN i).symm ⟨x, by dsimp [i]; omega⟩)⟩
    left_inv := fun p ↦ by
      rcases p with c | ⟨i, u | v⟩
      · have hc : role (eC c).1 = 0 := (eC c).2
        simp only [hc, ↓reduceDIte]; exact congrArg Sum.inl (eC.symm_apply_apply c)
      · have hu : role (eM i u).1 = 1 + i.1 := (eM i u).2
        have h0 : ¬ role (eM i u).1 = 0 := by omega
        have hle : role (eM i u).1 ≤ m := by omega
        have hEq : ∀ (j : Fin m) (hj : j = i) (hmem : role (eM i u).1 = 1 + j.1),
            (⟨j, .inl ((eM j).symm ⟨(eM i u).1, hmem⟩)⟩ :
              (k : Fin m) × (Fin (H₁.induce {x | role x = 1 + k.1}).card ⊕
                Fin (H₁.induce {x | role x = 1 + m + k.1}).card)) = ⟨i, .inl u⟩ := by
          intro j hj hmem; subst hj
          exact Sigma.ext rfl (heq_of_eq (congrArg Sum.inl ((eM j).symm_apply_apply u)))
        simp only [h0, hle, ↓reduceDIte]
        exact congrArg Sum.inr (hEq _ (Fin.ext (by change role (eM i u).1 - 1 = i.1; omega)) _)
      · have hv : role (eN i v).1 = 1 + m + i.1 := (eN i v).2
        have h0 : ¬ role (eN i v).1 = 0 := by omega
        have hle : ¬ role (eN i v).1 ≤ m := by omega
        have hEq : ∀ (j : Fin m) (hj : j = i) (hmem : role (eN i v).1 = 1 + m + j.1),
            (⟨j, .inr ((eN j).symm ⟨(eN i v).1, hmem⟩)⟩ :
              (k : Fin m) × (Fin (H₁.induce {x | role x = 1 + k.1}).card ⊕
                Fin (H₁.induce {x | role x = 1 + m + k.1}).card)) = ⟨i, .inr v⟩ := by
          intro j hj hmem; subst hj
          exact Sigma.ext rfl (heq_of_eq (congrArg Sum.inr ((eN j).symm_apply_apply v)))
        simp only [h0, hle, ↓reduceDIte]
        exact congrArg Sum.inr
          (hEq _ (Fin.ext (by change role (eN i v).1 - (1 + m) = i.1; omega)) _)
    right_inv := fun x ↦ by
      dsimp only
      split_ifs with h0 hle
      · exact congrArg Subtype.val (eC.apply_symm_apply ⟨x, h0⟩)
      · exact congrArg Subtype.val ((eM _).apply_symm_apply _)
      · exact congrArg Subtype.val ((eN _).apply_symm_apply _) }

private lemma pdrRoleEquiv_inl (H₁ : Graph) (m : ℕ) (role : Fin H₁.card → ℕ)
    (hRoleLt : ∀ x : Fin H₁.card, role x < 1 + 2 * m)
    (c : Fin (H₁.induce {x : Fin H₁.card | role x = 0}).card) :
    pdrRoleEquiv H₁ m role hRoleLt (.inl c) =
      (SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 0} c).1 := rfl

private lemma pdrRoleEquiv_inr_inl (H₁ : Graph) (m : ℕ) (role : Fin H₁.card → ℕ)
    (hRoleLt : ∀ x : Fin H₁.card, role x < 1 + 2 * m) (i : Fin m)
    (u : Fin (H₁.induce {x : Fin H₁.card | role x = 1 + i.1}).card) :
    pdrRoleEquiv H₁ m role hRoleLt (.inr ⟨i, .inl u⟩) =
      (SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 1 + i.1} u).1 :=
  rfl

private lemma pdrRoleEquiv_inr_inr (H₁ : Graph) (m : ℕ) (role : Fin H₁.card → ℕ)
    (hRoleLt : ∀ x : Fin H₁.card, role x < 1 + 2 * m) (i : Fin m)
    (v : Fin (H₁.induce {x : Fin H₁.card | role x = 1 + m + i.1}).card) :
    pdrRoleEquiv H₁ m role hRoleLt (.inr ⟨i, .inr v⟩) =
      (SimpleGraph.FinVertexLabeledGraph.induceIso H₁
        {x : Fin H₁.card | role x = 1 + m + i.1} v).1 := rfl

private lemma pdr_iso_H1 (H₁ : Graph) (m : ℕ) (role : Fin H₁.card → ℕ)
    (hRoleLt : ∀ x : Fin H₁.card, role x < 1 + 2 * m)
    (hModC : ∀ c x y : Fin H₁.card, role c = 0 → role x ≠ 0 → role y ≠ 0 →
      (H₁.graph.Adj c x ↔ H₁.graph.Adj c y))
    (hH1_cross : ∀ x y : Fin H₁.card, role x ≠ 0 → role y ≠ 0 →
      (pdrIdx m (role x) ≠ pdrIdx m (role y) → H₁.graph.Adj x y) ∧
      (pdrIdx m (role x) = pdrIdx m (role y) →
        decide (m < role x) ≠ decide (m < role y) → ¬ H₁.graph.Adj x y)) :
    let C := H₁.induce {x : Fin H₁.card | role x = 0}
    let M : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + i.1}
    let N_f : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + m + i.1}
    let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 0}
    let R : Set (Fin C.card) := {c | ∀ x : Fin H₁.card, role x ≠ 0 → H₁.graph.Adj (eC c).1 x}
    GraphEquiv H₁ (contextPlug C R (bigTensGraph (fun i ↦ parGraph (M i) (N_f i)))) := by
  intro C M N_f eC R
  rw [show bigTensGraph (fun i ↦ parGraph (M i) (N_f i)) =
      skeletonCompose (⊤ : SimpleGraph (Fin m)) (fun i ↦ parGraph (M i) (N_f i)) from
    LinearLogic.graphBigTens_def _]
  let eM := fun i : Fin m ↦ SimpleGraph.FinVertexLabeledGraph.induceIso H₁
    {x : Fin H₁.card | role x = 1 + i.1}
  let eN := fun i : Fin m ↦ SimpleGraph.FinVertexLabeledGraph.induceIso H₁
    {x : Fin H₁.card | role x = 1 + m + i.1}
  have hR_iff : ∀ (c : Fin C.card) (x : Fin H₁.card), role x ≠ 0 →
      (c ∈ R ↔ H₁.graph.Adj (eC c).1 x) := fun c x hx ↦
    ⟨fun hc ↦ hc x hx, fun hcx y hy ↦ (hModC (eC c).1 x y (eC c).2 hx hy).mp hcx⟩
  let eqv1 := pdrRoleEquiv H₁ m role hRoleLt
  have heqv1_c : ∀ c, eqv1 (.inl c) = (eC c).1 := pdrRoleEquiv_inl H₁ m role hRoleLt
  have heqv1_m : ∀ i u, eqv1 (.inr ⟨i, .inl u⟩) = (eM i u).1 :=
    pdrRoleEquiv_inr_inl H₁ m role hRoleLt
  have heqv1_n : ∀ i v, eqv1 (.inr ⟨i, .inr v⟩) = (eN i v).1 :=
    pdrRoleEquiv_inr_inr H₁ m role hRoleLt
  let ePar := fun i : Fin m ↦ SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N_f i)
  let eCongr : (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin m))
        (fun i ↦ (parGraph (M i) (N_f i)).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin m))
        (fun i ↦ (M i).toLabeledGraph.par (N_f i).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv
      (Equiv.sigmaCongrRight fun i ↦ (ePar i).toEquiv)
      (fun {p q} ↦ by
        rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
        rcases eq_or_ne i j with rfl | hij
        · rw [Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_apply,
            SimpleGraph.LabeledGraph.compose_adj_mk_same,
            SimpleGraph.LabeledGraph.compose_adj_mk_same]
          exact (ePar i).map_adj_iff
        · rw [Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_apply,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij])
      (fun ⟨i, x⟩ ↦ by
        rw [Equiv.sigmaCongrRight_apply, SimpleGraph.LabeledGraph.compose_label_mk,
          SimpleGraph.LabeledGraph.compose_label_mk]
        exact (ePar i).map_label x)
  let eBig := (SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin m))
      (fun i ↦ parGraph (M i) (N_f i))).trans eCongr
  let ePlug1 := (SimpleGraph.FinVertexLabeledGraph.plugIso C R
      (skeletonCompose (⊤ : SimpleGraph (Fin m)) (fun i ↦ parGraph (M i) (N_f i)))).trans
    (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _) eBig
      (fun _ ↦ Iff.rfl))
  have hadj1 : ∀ p q, H₁.graph.Adj (eqv1 p) (eqv1 q) ↔
      (C.toLabeledGraph.plug R (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin m))
        (fun i ↦ (M i).toLabeledGraph.par (N_f i).toLabeledGraph))).graph.Adj p q := by
    intro p q
    rcases p with c₁ | ⟨i, u₁ | v₁⟩ <;> rcases q with c₂ | ⟨j, u₂ | v₂⟩
    · rw [heqv1_c, heqv1_c, SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact eC.map_adj_iff.symm
    · rw [heqv1_c, heqv1_m, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
      exact (hR_iff c₁ _ (by have : role (eM j u₂).1 = 1 + j.1 := (eM j u₂).2; omega)).symm
    · rw [heqv1_c, heqv1_n, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
      exact (hR_iff c₁ _ (by have : role (eN j v₂).1 = 1 + m + j.1 := (eN j v₂).2; omega)).symm
    · rw [heqv1_m, heqv1_c, SimpleGraph.LabeledGraph.plug_adj_inr_inl, H₁.graph.adj_comm]
      exact (hR_iff c₂ _ (by have : role (eM i u₁).1 = 1 + i.1 := (eM i u₁).2; omega)).symm
    · rw [heqv1_m, heqv1_m, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      rcases eq_or_ne i j with rfl | hij
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same, SimpleGraph.LabeledGraph.par_adj_inl]
        exact (eM i).map_adj_iff.symm
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij, SimpleGraph.top_adj]
        have h1 : role (eM i u₁).1 = 1 + i.1 := (eM i u₁).2
        have h2 : role (eM j u₂).1 = 1 + j.1 := (eM j u₂).2
        refine iff_of_true ((hH1_cross _ _ (by omega) (by omega)).1 ?_) hij
        rw [h1, h2, pdrIdx_M i.2, pdrIdx_M j.2]; exact fun h ↦ hij (Fin.ext h)
    · rw [heqv1_m, heqv1_n, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      have h1 : role (eM i u₁).1 = 1 + i.1 := (eM i u₁).2
      have h2 : role (eN j v₂).1 = 1 + m + j.1 := (eN j v₂).2
      rcases eq_or_ne i j with rfl | hij
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same]
        refine iff_of_false ((hH1_cross _ _ (by omega) (by omega)).2
          (by rw [h1, h2, pdrIdx_M i.2, pdrIdx_N m i.1]) ?_)
          (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
        rw [h1, h2, decide_eq_false (show ¬ m < 1 + i.1 by omega),
          decide_eq_true (show m < 1 + m + i.1 by omega)]; decide
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij, SimpleGraph.top_adj]
        refine iff_of_true ((hH1_cross _ _ (by omega) (by omega)).1 ?_) hij
        rw [h1, h2, pdrIdx_M i.2, pdrIdx_N m j.1]; exact fun h ↦ hij (Fin.ext h)
    · rw [heqv1_n, heqv1_c, SimpleGraph.LabeledGraph.plug_adj_inr_inl, H₁.graph.adj_comm]
      exact (hR_iff c₂ _ (by have : role (eN i v₁).1 = 1 + m + i.1 := (eN i v₁).2; omega)).symm
    · rw [heqv1_n, heqv1_m, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      have h1 : role (eN i v₁).1 = 1 + m + i.1 := (eN i v₁).2
      have h2 : role (eM j u₂).1 = 1 + j.1 := (eM j u₂).2
      rcases eq_or_ne i j with rfl | hij
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same]
        refine iff_of_false ((hH1_cross _ _ (by omega) (by omega)).2
          (by rw [h1, h2, pdrIdx_N m i.1, pdrIdx_M i.2]) ?_)
          (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
        rw [h1, h2, decide_eq_true (show m < 1 + m + i.1 by omega),
          decide_eq_false (show ¬ m < 1 + i.1 by omega)]; decide
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij, SimpleGraph.top_adj]
        refine iff_of_true ((hH1_cross _ _ (by omega) (by omega)).1 ?_) hij
        rw [h1, h2, pdrIdx_N m i.1, pdrIdx_M j.2]; exact fun h ↦ hij (Fin.ext h)
    · rw [heqv1_n, heqv1_n, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      rcases eq_or_ne i j with rfl | hij
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same, SimpleGraph.LabeledGraph.par_adj_inr]
        exact (eN i).map_adj_iff.symm
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij, SimpleGraph.top_adj]
        have h1 : role (eN i v₁).1 = 1 + m + i.1 := (eN i v₁).2
        have h2 : role (eN j v₂).1 = 1 + m + j.1 := (eN j v₂).2
        refine iff_of_true ((hH1_cross _ _ (by omega) (by omega)).1 ?_) hij
        rw [h1, h2, pdrIdx_N m i.1, pdrIdx_N m j.1]; exact fun h ↦ hij (Fin.ext h)
  have hlbl1 : ∀ p, H₁.label (eqv1 p) =
      (C.toLabeledGraph.plug R (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin m))
        (fun i ↦ (M i).toLabeledGraph.par (N_f i).toLabeledGraph))).label p := by
    rintro (c | ⟨i, u | v⟩)
    · rw [heqv1_c, SimpleGraph.LabeledGraph.plug_label_inl]; exact (eC.map_label c).symm
    · rw [heqv1_m, SimpleGraph.LabeledGraph.plug_label_inr,
        SimpleGraph.LabeledGraph.compose_label_mk, SimpleGraph.LabeledGraph.par_label_inl]
      exact ((eM i).map_label u).symm
    · rw [heqv1_n, SimpleGraph.LabeledGraph.plug_label_inr,
        SimpleGraph.LabeledGraph.compose_label_mk, SimpleGraph.LabeledGraph.par_label_inr]
      exact ((eN i).map_label v).symm
  exact ⟨(ePlug1.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv1 (fun {p q} ↦ hadj1 p q)
    hlbl1)).symm⟩

private lemma pdr_iso_H2 (wList : List ℕ) (N t b m : ℕ)
    (hv1 : verifyGraphBlockB wList N t = true) (hv2 : verifyGraphBlockB wList N (t + 1) = true)
    (hnEq : blockCard wList N t = blockCard wList N (t + 1))
    (hPIrr : ∀ i < m, stepPAdj wList N b i i = false)
    (hPSym : ∀ i < m, ∀ j < m, stepPAdj wList N b i j = stepPAdj wList N b j i)
    (hSigRng : ∀ x < blockCard wList N t, stepMap wList N b x < blockCard wList N t)
    (hSigInj : ∀ x < blockCard wList N t, ∀ y < blockCard wList N t,
      x = y ∨ ¬ stepMap wList N b x = stepMap wList N b y)
    (hRoleLt : ∀ x < blockCard wList N t, stepRole wList N b x < 1 + 2 * m)
    (hModC : ∀ c < blockCard wList N t, ¬ stepRole wList N b c = 0 ∨
      ∀ x < blockCard wList N t, stepRole wList N b x = 0 ∨
        ∀ y < blockCard wList N t, stepRole wList N b y = 0 ∨
          blockAdj wList N t c x = blockAdj wList N t c y)
    (hSigLbl : ∀ x < blockCard wList N t,
      blockLbl wList N (t + 1) (stepMap wList N b x) = blockLbl wList N t x)
    (hH2Adj : ∀ x < blockCard wList N t, ∀ y < blockCard wList N t,
      blockAdj wList N (t + 1) (stepMap wList N b x) (stepMap wList N b y) =
        pdrExpectedAdj wList N t b m x y) :
    let H₁ := decodeBlockGraph wList N t hv1
    let H₂ := decodeBlockGraph wList N (t + 1) hv2
    let P := simpleGraphOfBool m (stepPAdj wList N b) hPIrr hPSym
    let role : Fin H₁.card → ℕ := fun x ↦ stepRole wList N b x.1
    let C := H₁.induce {x : Fin H₁.card | role x = 0}
    let M : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + i.1}
    let N_f : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + m + i.1}
    let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 0}
    let R : Set (Fin C.card) := {c | ∀ x : Fin H₁.card, role x ≠ 0 → H₁.graph.Adj (eC c).1 x}
    GraphEquiv H₂ (contextPlug C R (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N_f))) := by
  intro H₁ H₂ P role C M N_f eC R
  let eM := fun i : Fin m ↦ SimpleGraph.FinVertexLabeledGraph.induceIso H₁
    {x : Fin H₁.card | role x = 1 + i.1}
  let eN := fun i : Fin m ↦ SimpleGraph.FinVertexLabeledGraph.induceIso H₁
    {x : Fin H₁.card | role x = 1 + m + i.1}
  have hR_iff : ∀ (c : Fin C.card) (x : Fin H₁.card), role x ≠ 0 →
      (c ∈ R ↔ H₁.graph.Adj (eC c).1 x) := fun c x hx ↦
    ⟨fun hc ↦ hc x hx, fun hcx y hy ↦ by
      have heq := (((hModC (eC c).1.1 (eC c).1.2).resolve_left (fun h ↦ h (eC c).2)
        x.1 x.2).resolve_left hx y.1 y.2).resolve_left hy
      change blockAdj wList N t (eC c).1.1 y.1 = true; rw [← heq]; exact hcx⟩
  let eqv2 := (Equiv.sumCongr (Equiv.refl (Fin C.card))
      (Equiv.sigmaSumDistrib (fun i : Fin m ↦ Fin (M i).card)
        (fun i : Fin m ↦ Fin (N_f i).card))).symm.trans
    (pdrRoleEquiv H₁ m role (fun x ↦ hRoleLt x.1 x.2))
  have heqv2_c : ∀ c, eqv2 (.inl c) = (eC c).1 := fun _ ↦ rfl
  have heqv2_m : ∀ i u, eqv2 (.inr (.inl ⟨i, u⟩)) = (eM i u).1 := fun _ _ ↦ rfl
  have heqv2_n : ∀ i v, eqv2 (.inr (.inr ⟨i, v⟩)) = (eN i v).1 := fun _ _ ↦ rfl
  let sigFun : Fin H₁.card → Fin H₂.card := fun x ↦
    ⟨stepMap wList N b x.1, (by
      change stepMap wList N b x.1 < blockCard wList N (t + 1)
      rw [← hnEq]; exact hSigRng x.1 x.2)⟩
  let sigEqv := Equiv.ofBijective sigFun
    ((Fintype.bijective_iff_injective_and_card sigFun).mpr
      ⟨fun x y h ↦ Fin.ext ((hSigInj x.1 x.2 y.1 y.2).resolve_right fun hne ↦
        hne (congrArg Fin.val h)), by simp only [Fintype.card_fin]; exact hnEq⟩)
  let B₀ := parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N_f)
  let eB0 := (SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Pᶜ M)
    (skeletonCompose P N_f)).trans
    (SimpleGraph.LabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.composeIso Pᶜ M)
      (SimpleGraph.FinVertexLabeledGraph.composeIso P N_f))
  let ePlug2 := (SimpleGraph.FinVertexLabeledGraph.plugIso C R B₀).trans
    (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _) eB0
      (fun _ ↦ Iff.rfl))
  let eMid2 : (C.toLabeledGraph.plug R
      ((SimpleGraph.LabeledGraph.compose Pᶜ (fun i ↦ (M i).toLabeledGraph)).par
        (SimpleGraph.LabeledGraph.compose P (fun i ↦ (N_f i).toLabeledGraph)))).Iso
      H₂.toLabeledGraph :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (eqv2.trans sigEqv)
      (fun {p q} ↦ by
        change blockAdj wList N (t + 1) (stepMap wList N b (eqv2 p).1)
          (stepMap wList N b (eqv2 q).1) = true ↔ _
        rw [hH2Adj (eqv2 p).1 (eqv2 p).2 (eqv2 q).1 (eqv2 q).2]
        rcases p with c₁ | (⟨i, u₁⟩ | ⟨i, v₁⟩) <;> rcases q with c₂ | (⟨j, u₂⟩ | ⟨j, v₂⟩)
        · rw [heqv2_c, heqv2_c, pdrExpectedAdj_zero_left (eC c₁).2,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          exact eC.map_adj_iff.symm
        · rw [heqv2_c, heqv2_m, pdrExpectedAdj_zero_left (eC c₁).2,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          have h : role (eM j u₂).1 = 1 + j.1 := (eM j u₂).2
          exact (hR_iff c₁ (eM j u₂).1 (by omega)).symm
        · rw [heqv2_c, heqv2_n, pdrExpectedAdj_zero_left (eC c₁).2,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          have h : role (eN j v₂).1 = 1 + m + j.1 := (eN j v₂).2
          exact (hR_iff c₁ (eN j v₂).1 (by omega)).symm
        · rw [heqv2_m, heqv2_c, pdrExpectedAdj_zero_right (eC c₂).2,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          change H₁.graph.Adj (eM i u₁).1 (eC c₂).1 ↔ _
          have h : role (eM i u₁).1 = 1 + i.1 := (eM i u₁).2
          rw [H₁.graph.adj_comm]; exact (hR_iff c₂ (eM i u₁).1 (by omega)).symm
        · rw [heqv2_m, heqv2_m, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.par_adj_inl]
          rcases eq_or_ne i j with rfl | hij
          · rw [pdrExpectedAdj_same ((eM i u₁).2.trans (eM i u₂).2.symm),
              SimpleGraph.LabeledGraph.compose_adj_mk_same]; exact (eM i).map_adj_iff.symm
          · rw [pdrExpectedAdj_MM i.2 j.2 (fun h ↦ hij (Fin.ext h)) (eM i u₁).2 (eM j u₂).2,
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij, SimpleGraph.compl_adj]
            simp only [hij, ne_eq, not_false_eq_true, true_and, Bool.not_eq_true']
            change stepPAdj wList N b i.1 j.1 = false ↔ ¬ stepPAdj wList N b i.1 j.1 = true
            cases stepPAdj wList N b i.1 j.1 <;> simp
        · rw [heqv2_m, heqv2_n, pdrExpectedAdj_MN i.2 (eM i u₁).2 (eN j v₂).2,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr]
          exact iff_of_false Bool.false_ne_true
            (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
        · rw [heqv2_n, heqv2_c, pdrExpectedAdj_zero_right (eC c₂).2,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          change H₁.graph.Adj (eN i v₁).1 (eC c₂).1 ↔ _
          have h : role (eN i v₁).1 = 1 + m + i.1 := (eN i v₁).2
          rw [H₁.graph.adj_comm]; exact (hR_iff c₂ (eN i v₁).1 (by omega)).symm
        · rw [heqv2_n, heqv2_m, pdrExpectedAdj_NM j.2 (eN i v₁).2 (eM j u₂).2,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr]
          exact iff_of_false Bool.false_ne_true
            (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
        · rw [heqv2_n, heqv2_n, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.par_adj_inr]
          rcases eq_or_ne i j with rfl | hij
          · rw [pdrExpectedAdj_same ((eN i v₁).2.trans (eN i v₂).2.symm),
              SimpleGraph.LabeledGraph.compose_adj_mk_same]; exact (eN i).map_adj_iff.symm
          · rw [pdrExpectedAdj_NN (fun h ↦ hij (Fin.ext h)) (eN i v₁).2 (eN j v₂).2,
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij]; rfl)
      (fun p ↦ by
        change H₂.label (sigFun (eqv2 p)) = _
        have hlbl : H₂.label (sigFun (eqv2 p)) = H₁.label (eqv2 p) :=
          congrArg natToAtom (hSigLbl (eqv2 p).1 (eqv2 p).2)
        rw [hlbl]
        rcases p with c | (⟨i, u⟩ | ⟨i, v⟩)
        · rw [heqv2_c, SimpleGraph.LabeledGraph.plug_label_inl]; exact (eC.map_label c).symm
        · rw [heqv2_m, SimpleGraph.LabeledGraph.plug_label_inr,
            SimpleGraph.LabeledGraph.par_label_inl, SimpleGraph.LabeledGraph.compose_label_mk]
          exact ((eM i).map_label u).symm
        · rw [heqv2_n, SimpleGraph.LabeledGraph.plug_label_inr,
            SimpleGraph.LabeledGraph.par_label_inr, SimpleGraph.LabeledGraph.compose_label_mk]
          exact ((eN i).map_label v).symm)
  exact ⟨(ePlug2.trans eMid2).symm⟩

private lemma verifyPdrB_sound (wList : List ℕ) (N t b : ℕ)
    (hv1 : verifyGraphBlockB wList N t = true) (hv2 : verifyGraphBlockB wList N (t + 1) = true)
    (hstep : verifyPdrB wList N t b = true) :
    SeqStep GS (decodeBlockGraph wList N t hv1) (decodeBlockGraph wList N (t + 1) hv2) := by
  let H₁ := decodeBlockGraph wList N t hv1
  let m := stepP1 wList N b
  rw [verifyPdrB_def] at hstep
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not] at hstep
  rcases hstep with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnEq, hm4⟩, _⟩, hPIrr⟩, hPSym⟩, hPPrimeB⟩, hSigRng⟩, hSigInj⟩,
      hRoleLt⟩, hMNe⟩, hModC⟩, hSigLbl⟩, hH1Adj⟩, hH2Adj⟩
  let P : SimpleGraph (Fin m) := simpleGraphOfBool m (stepPAdj wList N b) hPIrr hPSym
  have hPPrime : P.IsPrimeGraph :=
    (isPrimeB_eq_true_iff P (stepPAdj wList N b) (fun _ _ ↦ Iff.rfl)).mp hPPrimeB
  let role : Fin H₁.card → ℕ := fun x ↦ stepRole wList N b x.1
  let C := H₁.induce {x : Fin H₁.card | role x = 0}
  let M : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + i.1}
  let N_f : Fin m → Graph := fun i ↦ H₁.induce {x : Fin H₁.card | role x = 1 + m + i.1}
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 0}
  let R : Set (Fin C.card) := {c | ∀ x : Fin H₁.card, role x ≠ 0 → H₁.graph.Adj (eC c).1 x}
  have hMpos : ∀ i : Fin m, 0 < (M i).card := fun i ↦ by
    obtain ⟨x, hxLt, hxRole⟩ := hMNe i.1 i.2
    exact Nat.zero_lt_of_lt
      ((SimpleGraph.FinVertexLabeledGraph.induceIso H₁ {x : Fin H₁.card | role x = 1 + i.1}).symm
        ⟨⟨x, hxLt⟩, hxRole⟩).2
  have hModC' : ∀ c x y : Fin H₁.card, role c = 0 → role x ≠ 0 → role y ≠ 0 →
      (H₁.graph.Adj c x ↔ H₁.graph.Adj c y) := fun c x y hc hx hy ↦ by
    have heq := (((hModC c.1 c.2).resolve_left (fun h ↦ h hc)
      x.1 x.2).resolve_left hx y.1 y.2).resolve_left hy
    exact iff_of_eq (congrArg (· = true) heq)
  have hH1_cross : ∀ x y : Fin H₁.card, role x ≠ 0 → role y ≠ 0 →
      (pdrIdx m (role x) ≠ pdrIdx m (role y) → H₁.graph.Adj x y) ∧
      (pdrIdx m (role x) = pdrIdx m (role y) →
        decide (m < role x) ≠ decide (m < role y) → ¬ H₁.graph.Adj x y) := fun x y hx hy ↦ by
    rcases ((hH1Adj x.1 x.2).resolve_left hx y.1 y.2).resolve_left hy with ⟨hd, hs⟩
    refine ⟨fun hne ↦ hd.resolve_left hne, fun heq hsd hadj ↦ ?_⟩
    have hfalse := hs.resolve_left (fun h ↦ h.elim (fun h' ↦ h' heq) hsd)
    change blockAdj wList N t x.1 y.1 = true at hadj; rw [hfalse] at hadj; cases hadj
  exact ⟨C, R, bigTensGraph (fun i ↦ parGraph (M i) (N_f i)),
    parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N_f), pdr, by simp [GS_eq],
    pdr_iff.mpr ⟨m, P, M, N_f, hm4, hPPrime, hMpos, rfl, rfl⟩,
    pdr_iso_H1 H₁ m role (fun x ↦ hRoleLt x.1 x.2) hModC' hH1_cross,
    pdr_iso_H2 wList N t b m hv1 hv2 hnEq hPIrr hPSym hSigRng hSigInj hRoleLt hModC hSigLbl hH2Adj⟩

/-- Soundness of `verifyGSProof`: any accepted certificate implies `Proves GS G`. -/
public theorem verifyGSProof_sound (G : Graph) (wList : List ℕ)
    (h : verifyGSProof (graphToNatList G) wList = true) : Proves GS G := by
  rw [verifyGSProof_def, graphToNatList_min_zero] at h
  by_cases hN0 : G.card = 0
  · exact seqDeriv_iff_derives.mp (SeqDeriv.iso ⟨(isoEmptyOfCardZero hN0).symm⟩)
  · simp only [hN0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hk1, hBlocks⟩, h0Card⟩, hFinal⟩, hSteps⟩
    set k := min (wList.getD 0 0) wList.length
    have hChain : ∀ t (ht : t ≤ k),
        SeqDeriv GS unitGraph (decodeBlockGraph wList G.card t (hBlocks t (by omega))) := by
      intro t ht
      induction t with
      | zero =>
        exact SeqDeriv.iso ⟨(isoEmptyOfCardZero (show (decodeBlockGraph wList G.card 0
          (hBlocks 0 (by omega))).card = 0 from h0Card)).symm⟩
      | succ t ih =>
        have hst := hSteps t (by omega)
        rw [verifyStepB_def] at hst; dsimp only at hst
        refine SeqDeriv.snoc (ih (by omega)) ?_
        split_ifs at hst
        · exact verifyAidrB_sound wList G.card t (wBase G.card k t)
            (hBlocks t (by omega)) (hBlocks (t + 1) (by omega)) hst
        · exact verifySsdrB_sound wList G.card t (wBase G.card k t)
            (hBlocks t (by omega)) (hBlocks (t + 1) (by omega)) hst
        · exact verifyPdrB_sound wList G.card t (wBase G.card k t)
            (hBlocks t (by omega)) (hBlocks (t + 1) (by omega)) hst
    have hkDeriv := hChain k le_rfl
    rw [verifyFinalGraphB_def] at hFinal
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hFinal
    rcases hFinal with ⟨⟨hkCard, hkLbl⟩, hkAdj⟩
    let Hk := decodeBlockGraph wList G.card k (hBlocks k (by omega))
    have hEqv : GraphEquiv Hk G := by
      refine ⟨SimpleGraph.LabeledGraph.Iso.ofEquiv (finCongr hkCard) (fun {u v} ↦ ?_) (fun u ↦ ?_)⟩
      · have hadj := hkAdj u.1 (by rw [← hkCard]; exact u.2) v.1 (by rw [← hkCard]; exact v.2)
        have hG := graphToNatList_getD_adj G (finCongr hkCard u) (finCongr hkCard v)
        change G.graph.Adj (finCongr hkCard u) (finCongr hkCard v) ↔
          blockAdj wList G.card k u.1 v.1 = true
        rw [← hG]; exact iff_of_eq (congrArg (· = true) hadj.symm)
      · have hlbl := hkLbl u.1 (by rw [← hkCard]; exact u.2)
        have hG := graphToNatList_getD_lbl G (finCongr hkCard u)
        change G.label (finCongr hkCard u) = natToAtom (blockLbl wList G.card k u.1)
        rw [hlbl, ← natToAtom_atomToNat (G.label (finCongr hkCard u)), ← hG]; rfl
    exact seqDeriv_iff_derives.mp (hkDeriv.iso_right hEqv)

end

end Papers.arxiv_2012_01102
