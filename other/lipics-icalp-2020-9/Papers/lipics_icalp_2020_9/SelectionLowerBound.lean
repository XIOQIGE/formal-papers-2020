module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Bassilakis, Andrew Drucker, Mika Göös,
   Lunjia Hu, Weiyun Ma, and Li-Yang Tan, "The Power of Many Samples in Query Complexity",
   lipics-icalp-2020-9, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2020_9.Defs
public import Papers.lipics_icalp_2020_9.ErrorReduction
public import Papers.lipics_icalp_2020_9.Selection
public import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Selection Lower Bound on Parity: Theorem 1.3 (Items 2 and 3)

This module constructs Shaltiel's parity distribution `xorSelectionDist` (`n ≥ 3`) and proves
items 2 and 3 of **Theorem 1.3**: `Corr_{1/3}(XOR_n, P) ≤ 40000` and
`Sel_{1/2 - 1/200}(XOR_n, D) ≤ 1`, whereas `Sel_{1/3}(XOR_n, D) ≥ n - 2`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9


/-- For `n ≥ 3` and fixed bits `b, c : Bool`, there are exactly `2^(n - 3)` bitstrings `x` with
`x 0 = c`, `x 1 = c`, and `parity n x = b`. -/
private theorem card_parity_firstTwo_eq {n : ℕ} (hn : 3 ≤ n) (b c : Bool) :
    (Finset.univ.filter fun x : Cslib.BitString n =>
      x ⟨0, by omega⟩ = c ∧ x ⟨1, by omega⟩ = c ∧ Cslib.parity n x = b).card = 2 ^ (n - 3) := by
  let S := Finset.univ.filter fun x : Cslib.BitString n =>
    x ⟨0, by omega⟩ = c ∧ x ⟨1, by omega⟩ = c ∧ Cslib.parity n x = b
  let restSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 3 ≤ i.1
  let mkX (y : Fin (n - 3) → Bool) : Cslib.BitString n := fun i =>
    if h0 : i.1 = 0 then c
    else if h1 : i.1 = 1 then c
    else if h2 : i.1 = 2 then b ^^ Cslib.parity (n - 3) y
    else y ⟨i.1 - 3, by omega⟩
  have hmk_parity (y : Fin (n - 3) → Bool) : Cslib.parity n (mkX y) = b := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have hunion : ({i0, i1, i2} : Finset (Fin n)) ∪ restSet = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, iff_true, restSet, i0, i1, i2]
      omega
    have hdisj : Disjoint ({i0, i1, i2} : Finset (Fin n)) restSet := by
      rw [Finset.disjoint_left]
      intro i hi hrest
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, restSet] at hrest
      omega
    have hpar_def : Cslib.parity n (mkX y) = Cslib.parityOn Finset.univ (mkX y) := rfl
    rw [hpar_def, ← hunion, Cslib.parityOn_union hdisj]
    have h012 : Cslib.parityOn ({i0, i1, i2} : Finset (Fin n)) (mkX y) =
        (b ^^ Cslib.parity (n - 3) y) := by
      have h0 : i0 ∉ ({i1, i2} : Finset (Fin n)) := by simp [Fin.ext_iff, i0, i1, i2]
      have h1 : i1 ∉ ({i2} : Finset (Fin n)) := by simp [Fin.ext_iff, i1, i2]
      rw [Cslib.parityOn_insert h0, Cslib.parityOn_insert h1, Cslib.parityOn_singleton]
      have hx0 : mkX y i0 = c := by simp [mkX, i0]
      have hx1 : mkX y i1 = c := by simp [mkX, i1]
      have hx2 : mkX y i2 = (b ^^ Cslib.parity (n - 3) y) := by simp [mkX, i2]
      rw [hx0, hx1, hx2]
      cases c <;> cases (b ^^ Cslib.parity (n - 3) y) <;> rfl
    have hrest : Cslib.parityOn restSet (mkX y) = Cslib.parity (n - 3) y := by
      unfold Cslib.parity
      rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
      refine Finset.sum_bij (fun i hi => ⟨i.1 - 3, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hval := Fin.mk.inj heq
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨j.1 + 3, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp [restSet]
      · intro i hi
        have h3 : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
        have hne0 : i.1 ≠ 0 := by omega
        have hne1 : i.1 ≠ 1 := by omega
        have hne2 : i.1 ≠ 2 := by omega
        simp [mkX, hne0, hne1, hne2]
    rw [h012, hrest]
    cases b <;> cases Cslib.parity (n - 3) y <;> rfl
  let e : (Fin (n - 3) → Bool) ≃ S :=
    { toFun := fun y => ⟨mkX y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        refine ⟨by simp [mkX], by simp [mkX], hmk_parity y⟩⟩⟩
      invFun := fun x j => x.1 ⟨j.1 + 3, by omega⟩
      left_inv := fun y => by
        funext j
        have hne1 : j.1 + 3 ≠ 1 := by omega
        have hne2 : j.1 + 3 ≠ 2 := by omega
        simp [mkX, hne1, hne2]
      right_inv := fun ⟨x, hx⟩ => by
        obtain ⟨_, hx0, hx1, hpar⟩ := Finset.mem_filter.mp hx
        apply Subtype.ext
        funext i
        dsimp only
        by_cases h0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi, hx0]; simp [mkX]
        · by_cases h1 : i.1 = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [hi, hx1]; simp [mkX]
          · by_cases h2 : i.1 = 2
            · have hi : i = ⟨2, by omega⟩ := Fin.ext h2
              rw [hi]
              have hrest_eq : ∀ j : Fin n, j ≠ ⟨2, by omega⟩ →
                  mkX (fun k : Fin (n - 3) => x ⟨k.1 + 3, by omega⟩) j = x j := by
                intro j hj
                by_cases hj0 : j.1 = 0
                · have : j = ⟨0, by omega⟩ := Fin.ext hj0
                  rw [this, hx0]; simp [mkX]
                · by_cases hj1 : j.1 = 1
                  · have : j = ⟨1, by omega⟩ := Fin.ext hj1
                    rw [this, hx1]; simp [mkX]
                  · have hj2 : j.1 ≠ 2 := fun h => hj (Fin.ext h)
                    have hj3 : 3 ≤ j.1 := by omega
                    simp only [mkX, hj0, hj1, hj2, ↓reduceDIte]
                    congr 1; exact Fin.ext (by dsimp; omega)
              have hpm := hmk_parity (fun k : Fin (n - 3) => x ⟨k.1 + 3, by omega⟩)
              let i2 : Fin n := ⟨2, by omega⟩
              have hun : insert i2 (Finset.univ.erase i2) = Finset.univ :=
                Finset.insert_erase (Finset.mem_univ i2)
              have hp1 : Cslib.parity n (mkX (fun k => x ⟨k.1 + 3, by omega⟩)) =
                  (mkX (fun k => x ⟨k.1 + 3, by omega⟩) i2 ^^
                    Cslib.parityOn (Finset.univ.erase i2)
                      (mkX (fun k => x ⟨k.1 + 3, by omega⟩))) := by
                change Cslib.parityOn Finset.univ _ = _
                conv_lhs => rw [← hun]
                rw [Cslib.parityOn_insert (Finset.notMem_erase i2 _)]
              have hp2 : Cslib.parity n x =
                  (x i2 ^^ Cslib.parityOn (Finset.univ.erase i2) x) := by
                change Cslib.parityOn Finset.univ _ = _
                conv_lhs => rw [← hun]
                rw [Cslib.parityOn_insert (Finset.notMem_erase i2 _)]
              have hcongr : Cslib.parityOn (Finset.univ.erase i2)
                    (mkX (fun k => x ⟨k.1 + 3, by omega⟩)) =
                  Cslib.parityOn (Finset.univ.erase i2) x :=
                Cslib.parityOn_congr fun j hj => hrest_eq j (Finset.ne_of_mem_erase hj)
              rw [hpm, hcongr] at hp1
              rw [hpar] at hp2
              have heq := hp1.symm.trans hp2
              cases hA : mkX (fun k => x ⟨k.1 + 3, by omega⟩) i2 <;>
                cases hB : x i2 <;>
                cases hC : Cslib.parityOn (Finset.univ.erase i2) x <;>
                simp_all [i2]
            · simp only [mkX, h0, h1, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega) }
  have hc : Fintype.card (Fin (n - 3) → Bool) = Fintype.card S := Fintype.card_congr e
  rw [Fintype.card_coe] at hc
  simpa [S] using hc.symm

/-- Weight of a single bitstring `x` in component `b` (`false` for `d0`, `true` for `d1`) of
Shaltiel's parity distribution (`α = 1/100`). -/
private noncomputable def xorCompWeight {n : ℕ} (hn : 3 ≤
    n) (b : Bool) (x : Cslib.BitString n) : ℝ :=
  if Cslib.parity n x = b ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then
    (if x ⟨0, by omega⟩ = b then (101 / 100 : ℝ) else (99 / 100 : ℝ)) / (2 : ℝ) ^ (n - 2)
  else 0

private theorem sum_xorCompWeight {n : ℕ} (hn : 3 ≤ n) (b : Bool) :
    ∑ x : Cslib.BitString n, xorCompWeight hn b x = 1 := by
  let Strue := Finset.univ.filter fun x : Cslib.BitString n =>
    x ⟨0, by omega⟩ = b ∧ x ⟨1, by omega⟩ = b ∧ Cslib.parity n x = b
  let Sfalse := Finset.univ.filter fun x : Cslib.BitString n =>
    x ⟨0, by omega⟩ = !b ∧ x ⟨1, by omega⟩ = !b ∧ Cslib.parity n x = b
  have hdisj : Disjoint Strue Sfalse := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b' := (Finset.mem_filter.mp h2).2.1
    rw [a] at b'
    cases b <;> simp at b'
  have hsum : ∑ x : Cslib.BitString n, xorCompWeight hn b x =
      ∑ x ∈ Strue ∪ Sfalse, xorCompWeight hn b x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    unfold xorCompWeight
    by_cases h : Cslib.parity n x = b ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩
    · exfalso; apply hx
      rw [Finset.mem_union]
      by_cases h0 : x ⟨0, by omega⟩ = b
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h.2.symm.trans h0, h.1⟩
      · right
        have h0' : x ⟨0, by omega⟩ = !b := by
          cases hx0 : x ⟨0, by omega⟩ <;> cases b <;> simp_all
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0', h.2.symm.trans h0', h.1⟩
    · simp [h]
  rw [hsum, Finset.sum_union hdisj]
  have hS1 : ∑ x ∈ Strue, xorCompWeight hn b x =
      (2 : ℝ) ^ (n - 3) * ((101 / 100 : ℝ) / (2 : ℝ) ^ (n - 2)) := by
    have hconst : ∀ x ∈ Strue, xorCompWeight hn b x = (101 / 100 : ℝ) / (2 : ℝ) ^ (n - 2) := by
      intro x hx
      obtain ⟨_, h0, h1, hp⟩ := Finset.mem_filter.mp hx
      unfold xorCompWeight
      have heq : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := h0.trans h1.symm
      simp [hp, heq, h1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_parity_firstTwo_eq hn b b,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hS2 : ∑ x ∈ Sfalse, xorCompWeight hn b x =
      (2 : ℝ) ^ (n - 3) * ((99 / 100 : ℝ) / (2 : ℝ) ^ (n - 2)) := by
    have hconst : ∀ x ∈ Sfalse, xorCompWeight hn b x = (99 / 100 : ℝ) / (2 : ℝ) ^ (n - 2) := by
      intro x hx
      obtain ⟨_, h0, h1, hp⟩ := Finset.mem_filter.mp hx
      unfold xorCompWeight
      have heq : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := h0.trans h1.symm
      have hne : x ⟨1, by omega⟩ ≠ b := by rw [h1]; cases b <;> simp
      simp [hp, heq, hne]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_parity_firstTwo_eq hn b (!b),
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hS1, hS2]
  have hpow : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
    have hsub : n - 2 = (n - 3) + 1 := by omega
    rw [hsub, pow_succ, mul_comm]
  rw [hpow]
  have hpos : (2 : ℝ) ^ (n - 3) ≠ 0 := by positivity
  field_simp [hpos]
  norm_num

private theorem xorCompWeight_nonneg {n : ℕ} (hn : 3 ≤ n) (b : Bool) (x : Cslib.BitString n) :
    0 ≤ xorCompWeight hn b x := by
  unfold xorCompWeight
  split_ifs <;> positivity

/-- Shaltiel's parity distribution pair for `XOR_n` (`n ≥ 3`):
`x_0 = x_1` and `Pr[x_0 = XOR_n(x)] = (1 + 1/100)/2 = 101/200`. -/
noncomputable def xorSelectionDist (n : ℕ) (hn : 3 ≤ n) :
    DistPair (ofTotal (Cslib.parity n)) where
  d0 := PMF.ofFintype (fun x => ENNReal.ofReal (xorCompWeight hn false x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => xorCompWeight_nonneg hn false x),
      sum_xorCompWeight, ENNReal.ofReal_one])
  d1 := PMF.ofFintype (fun x => ENNReal.ofReal (xorCompWeight hn true x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => xorCompWeight_nonneg hn true x),
      sum_xorCompWeight, ENNReal.ofReal_one])
  supp_d0 := fun x hx => by
    rw [PMF.mem_support_iff] at hx
    change ENNReal.ofReal (xorCompWeight hn false x) ≠ 0 at hx
    unfold xorCompWeight at hx
    by_contra hne
    have hnf : Cslib.parity n x ≠ false := fun h => hne (by simp [ofTotal_apply, h])
    simp [hnf] at hx
  supp_d1 := fun x hx => by
    rw [PMF.mem_support_iff] at hx
    change ENNReal.ofReal (xorCompWeight hn true x) ≠ 0 at hx
    unfold xorCompWeight at hx
    by_contra hne
    have hnt : Cslib.parity n x ≠ true := fun h => hne (by simp [ofTotal_apply, h])
    simp [hnt] at hx

private theorem mix_xorSelectionDist_toReal {n : ℕ} (hn : 3 ≤ n) (x : Cslib.BitString n) :
    (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1 x).toReal =
      if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then
        (if x ⟨0, by omega⟩ = Cslib.parity n x then (101 / 100 : ℝ) else (99 / 100 : ℝ)) /
          (2 : ℝ) ^ (n - 1)
      else 0 := by
  rw [mix_apply_toReal]
  have hd0 : ((xorSelectionDist n hn).d0 x).toReal = xorCompWeight hn false x := by
    change (ENNReal.ofReal (xorCompWeight hn false x)).toReal = _
    exact ENNReal.toReal_ofReal (xorCompWeight_nonneg hn false x)
  have hd1 : ((xorSelectionDist n hn).d1 x).toReal = xorCompWeight hn true x := by
    change (ENNReal.ofReal (xorCompWeight hn true x)).toReal = _
    exact ENNReal.toReal_ofReal (xorCompWeight_nonneg hn true x)
  rw [hd0, hd1]
  unfold xorCompWeight
  have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ, mul_comm]
  rw [hpow]
  cases hp : Cslib.parity n x <;>
    cases h0 : x ⟨0, by omega⟩ <;>
    cases h1 : x ⟨1, by omega⟩ <;>
    simp <;> ring

/-- **Lower bound for Theorem 1.3 (Items 2 & 3)**: Any selection tree of depth `< n - 2` has error
at least `99 / 200 > 1 / 3` on Shaltiel's parity distribution. -/
theorem selectionError_xorSelectionDist_ge {n k : ℕ} (hn : 3 ≤ n)
    (t : AlphabetDecisionTree (Fin k × Fin n) Bool (Fin k × Bool)) (hd : t.depth < n - 2) :
    (99 / 200 : ℝ) ≤
      selectionError (ofTotal (Cslib.parity n)) t
        (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1) := by
  classical
  let D := mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1
  -- By induction on `t` with partial assignment `ρ` fixing at most `s` coordinates, with `s +
  -- t.depth < n - 2`.
  have hind : ∀ (t' : AlphabetDecisionTree (Fin k × Fin n) Bool (Fin k × Bool))
      (ρ : PartialAssign (Fin k × Fin n) Bool),
      (Finset.univ.filter fun p : Fin k × Fin n => (ρ p).isSome).card + t'.depth < n - 2 →
      (99 / 200 : ℝ) * (∑ x : Fin k × Fin n →
        Bool, if ρ.Agrees x then (sampleProd D k x).toReal else 0) ≤
        ∑ x : Fin k × Fin n → Bool,
          if ρ.Agrees x then
            (sampleProd D k x).toReal *
              if ofTotal (Cslib.parity n) (fun i => x ((t'.eval x).1, i)) = some (t'.eval x).2
              then 0 else 1
          else 0 := by
    intro t'
    induction t' with
    | leaf out =>
      intro ρ hcard
      rcases out with ⟨j, b⟩
      simp only [AlphabetDecisionTree.depth_leaf, add_zero] at hcard
      -- There exists a suffix coordinate `r ≥ 2` unqueried in sample `j`.
      let suffix : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 2 ≤ i.1
      have hcard_suf : suffix.card = n - 2 := by
        let pref : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hdisj : Disjoint pref suffix := by
          rw [Finset.disjoint_left]
          intro i hi hs
          simp only [pref, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
          simp only [suffix, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          omega
        have hunion : pref ∪ suffix = Finset.univ := by
          ext i
          simp only [pref, suffix, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, iff_true]
          omega
        have hcard_pref : pref.card = 2 :=
          Finset.card_pair (by simp [Fin.ext_iff])
        have hadd := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_pref] at hadd
        omega
      let queriedInJ : Finset (Fin n) := suffix.filter fun i => (ρ (j, i)).isSome
      have hq_le : queriedInJ.card ≤
        (Finset.univ.filter fun p : Fin k × Fin n => (ρ p).isSome).card := by
        refine Finset.card_le_card_of_injOn (fun i => (j, i)) ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq
          exact congrArg Prod.snd heq
      have hlt : queriedInJ.card < suffix.card := by omega
      have hne_sdiff : (suffix \ queriedInJ).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : suffix ⊆ queriedInJ := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨r, hr_mem⟩ := hne_sdiff
      have hr2 : 2 ≤ r.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr_mem).1).2
      have hr_none : ρ (j, r) = none := by
        have hnot := (Finset.mem_sdiff.mp hr_mem).2
        simp only [queriedInJ, Finset.mem_filter, (Finset.mem_sdiff.mp hr_mem).1, true_and] at hnot
        cases hρ : ρ (j, r)
        · rfl
        · simp [hρ] at hnot
      -- Involution flipping coordinate `(j, r)`.
      let flip : (Fin k × Fin n → Bool) ≃ (Fin k × Fin n → Bool) :=
        { toFun := fun x => Function.update x (j, r) (!x (j, r))
          invFun := fun x => Function.update x (j, r) (!x (j, r))
          left_inv := fun x => by
            funext p
            by_cases hp : p = (j, r)
            · subst hp; simp
            · simp [hp]
          right_inv := fun x => by
            funext p
            by_cases hp : p = (j, r)
            · subst hp; simp
            · simp [hp] }
      have hflip_agrees (x : Fin k × Fin n → Bool) : ρ.Agrees (flip x) ↔ ρ.Agrees x := by
        constructor <;> intro hag p a hpa
        · by_cases hp : p = (j, r)
          · subst hp; rw [hr_none] at hpa; cases hpa
          · simpa [flip, hp] using hag p a hpa
        · by_cases hp : p = (j, r)
          · subst hp; rw [hr_none] at hpa; cases hpa
          · simpa [flip, hp] using hag p a hpa
      -- Pointwise inequality for each pair `(x, flip x)`.
      have hpair (x : Fin k × Fin n → Bool) :
          (99 / 200 : ℝ) * ((sampleProd D k x).toReal + (sampleProd D k (flip x)).toReal) ≤
            (sampleProd D k x).toReal *
              (if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1) +
            (sampleProd D k (flip x)).toReal *
              (if ofTotal (Cslib.parity n) (fun i => flip x (j, i)) = some b then 0 else 1) := by
        -- Factor out the product over all samples `j' ≠ j`.
        let P_other : ℝ := ∏ j' ∈ Finset.univ.erase j, (D (fun i => x (j', i))).toReal
        have hP_other_nn : 0 ≤ P_other := Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
        have hsp_x : (sampleProd D k x).toReal = P_other * (D (fun i => x (j, i))).toReal := by
          rw [sampleProd_apply_toReal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
        have hsp_fx : (sampleProd D k (flip x)).toReal =
            P_other * (D (fun i => flip x (j, i))).toReal := by
          rw [sampleProd_apply_toReal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun j' hj' => ?_
          have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
          have hfun : (fun i => flip x (j', i)) = fun i => x (j', i) := by
            funext i
            have hp : (j', i) ≠ (j, r) := fun h => hne (congrArg Prod.fst h)
            simp [flip, hp]
          rw [hfun]
        have hxj_flip : (fun i => flip x (j, i)) =
            Function.update (fun i => x (j, i)) r (!x (j, r)) := by
          funext i
          by_cases hi : i = r
          · subst hi; simp [flip]
          · have hp : (j, i) ≠ (j, r) := fun h => hi (congrArg Prod.snd h)
            simp [flip, hi, hp]
        have hpar_flip : Cslib.parity n (fun i => flip x (j, i)) =
            !Cslib.parity n (fun i => x (j, i)) := by
          rw [hxj_flip]
          exact Cslib.parity_update_not (fun i => x (j, i)) r
        have h0_eq : flip x (j, ⟨0, by omega⟩) = x (j, ⟨0, by omega⟩) := by
          have hp : (j, (⟨0, by omega⟩ : Fin n)) ≠ (j, r) := fun h => by
            have := congrArg (fun p : Fin k × Fin n => p.2.1) h; dsimp at this; omega
          simp [flip, hp]
        have h1_eq : flip x (j, ⟨1, by omega⟩) = x (j, ⟨1, by omega⟩) := by
          have hp : (j, (⟨1, by omega⟩ : Fin n)) ≠ (j, r) := fun h => by
            have := congrArg (fun p : Fin k × Fin n => p.2.1) h; dsimp at this; omega
          simp [flip, hp]
        rw [hsp_x, hsp_fx]
        -- Compare `(D x_j).toReal` and `(D (flip x)_j).toReal`.
        have hD_x := mix_xorSelectionDist_toReal hn (fun i => x (j, i))
        have hD_fx := mix_xorSelectionDist_toReal hn (fun i => flip x (j, i))
        dsimp only [D]
        rw [hD_x, hD_fx, h0_eq, h1_eq]
        by_cases h01 : x (j, ⟨0, by omega⟩) = x (j, ⟨1, by omega⟩)
        · simp only [h01, ↓reduceIte, ofTotal_apply, Option.some.injEq, hpar_flip]
          have hscale_nn : 0 ≤ P_other / (2 : ℝ) ^ (n - 1) :=
            div_nonneg hP_other_nn (by positivity)
          have hrew (a : ℝ) : P_other * (a / (2 : ℝ) ^ (n - 1)) =
              (P_other / (2 : ℝ) ^ (n - 1)) * a := by ring
          cases hpx : Cslib.parity n (fun i => x (j, i)) <;>
            cases hx1 : x (j, ⟨1, by omega⟩) <;>
            cases b <;>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, hrew] <;>
            nlinarith
        · simp [h01]
      -- Sum `hpair` over all `x` and divide by 2!
      have hsum_flip (F : (Fin k × Fin n → Bool) → ℝ) :
          ∑ x : Fin k × Fin n → Bool, (if ρ.Agrees x then F (flip x) else 0) =
          ∑ x : Fin k × Fin n → Bool, (if ρ.Agrees x then F x else 0) := by
        rw [← Equiv.sum_comp flip]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hinv : flip (flip x) = x := flip.left_inv x
        rw [hinv, hflip_agrees]
      have h2L : 2 * ((99 / 200 : ℝ) *
            ∑ x : Fin k × Fin n → Bool, if ρ.Agrees x then (sampleProd D k x).toReal else 0) =
          ∑ x : Fin k × Fin n → Bool,
            if ρ.Agrees x then
              (99 / 200 : ℝ) * ((sampleProd D k x).toReal + (sampleProd D k (flip x)).toReal)
            else 0 := by
        have h1 := hsum_flip (fun x => (sampleProd D k x).toReal)
        have hadd : (∑ x : Fin k × Fin n →
          Bool, if ρ.Agrees x then (sampleProd D k x).toReal else 0) +
            (∑ x : Fin k × Fin n →
              Bool, if ρ.Agrees x then (sampleProd D k (flip x)).toReal else 0) =
            ∑ x : Fin k × Fin n → Bool,
              if ρ.Agrees x then (sampleProd D k x).toReal + (sampleProd D k (flip x)).toReal
              else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        have h2 : 2 * ((99 / 200 : ℝ) *
              ∑ x : Fin k × Fin n → Bool, if ρ.Agrees x then (sampleProd D k x).toReal else 0) =
            (99 / 200 : ℝ) * ((∑ x : Fin k × Fin n → Bool,
                if ρ.Agrees x then (sampleProd D k x).toReal else 0) +
              (∑ x : Fin k × Fin n → Bool,
                if ρ.Agrees x then (sampleProd D k (flip x)).toReal else 0)) := by
          rw [h1]; ring
        rw [h2, hadd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      have h2R : 2 * (∑ x : Fin k × Fin n → Bool,
            if ρ.Agrees x then
              (sampleProd D k x).toReal *
                if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1
            else 0) =
          ∑ x : Fin k × Fin n → Bool,
            if ρ.Agrees x then
              (sampleProd D k x).toReal *
                (if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1) +
              (sampleProd D k (flip x)).toReal *
                (if ofTotal (Cslib.parity n) (fun i => flip x (j, i)) = some b then 0 else 1)
            else 0 := by
        have h1 := hsum_flip (fun x => (sampleProd D k x).toReal *
          if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1)
        have h2 : 2 * (∑ x : Fin k × Fin n → Bool,
              if ρ.Agrees x then
                (sampleProd D k x).toReal *
                  if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1
              else 0) =
            (∑ x : Fin k × Fin n → Bool,
              if ρ.Agrees x then
                (sampleProd D k x).toReal *
                  if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1
              else 0) +
            (∑ x : Fin k × Fin n → Bool,
              if ρ.Agrees x then
                (sampleProd D k (flip x)).toReal *
                  if ofTotal (Cslib.parity n) (fun i => flip x (j, i)) = some b then 0 else 1
              else 0) := by
          rw [h1]; ring
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      have hle : ∑ x : Fin k × Fin n → Bool,
            (if ρ.Agrees x then
              (99 / 200 : ℝ) * ((sampleProd D k x).toReal + (sampleProd D k (flip x)).toReal)
            else 0) ≤
          ∑ x : Fin k × Fin n → Bool,
            if ρ.Agrees x then
              (sampleProd D k x).toReal *
                (if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1) +
              (sampleProd D k (flip x)).toReal *
                (if ofTotal (Cslib.parity n) (fun i => flip x (j, i)) = some b then 0 else 1)
            else 0 :=
        Finset.sum_le_sum fun x _ => by
          by_cases hag : ρ.Agrees x
          · simp only [hag, ↓reduceIte]; exact hpair x
          · simp only [hag, ↓reduceIte, le_rfl]
      rw [← h2L, ← h2R] at hle
      have hle' : (99 / 200 : ℝ) *
            (∑ x : Fin k × Fin n → Bool, if ρ.Agrees x then (sampleProd D k x).toReal else 0) ≤
          ∑ x : Fin k × Fin n → Bool,
            if ρ.Agrees x then
              (sampleProd D k x).toReal *
                if ofTotal (Cslib.parity n) (fun i => x (j, i)) = some b then 0 else 1
            else 0 := by linarith
      simp only [AlphabetDecisionTree.eval_leaf]
      convert hle'
      exact if_congr Iff.rfl rfl rfl
    | node p ch ih =>
      intro ρ hcard
      have hsub_card (a : Bool) :
          (Finset.univ.filter fun q : Fin k × Fin n =>
            (Function.update ρ p (some a) q).isSome).card + (ch a).depth < n - 2 := by
        have hch_d : (ch a).depth + 1 ≤ (AlphabetDecisionTree.node p ch).depth := by
          simp only [AlphabetDecisionTree.depth_node]
          exact Nat.add_le_add_right
            (Finset.le_sup (f := fun s => (ch s).depth) (Finset.mem_univ a)) 1
        have hfilt_sub : (Finset.univ.filter fun q : Fin k × Fin n =>
            (Function.update ρ p (some a) q).isSome) ⊆
            insert p (Finset.univ.filter fun q : Fin k × Fin n => (ρ q).isSome) := by
          intro q hq
          by_cases hqp : q = p
          · subst hqp; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            have := (Finset.mem_filter.mp hq).2
            simpa [hqp] using this
        have hle_c := (Finset.card_le_card hfilt_sub).trans (Finset.card_insert_le _ _)
        omega
      cases hρp : ρ p with
      | some a =>
        have hupd : Function.update ρ p (some a) = ρ := Function.update_eq_self_iff.mpr hρp.symm
        have hih := ih a ρ (by rw [← hupd]; exact hsub_card a)
        refine hih.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        by_cases hag : ρ.Agrees x
        · have hx : x p = a := hag p a hρp
          simp [hag, AlphabetDecisionTree.eval_node, hx]
        · simp [hag]
      | none =>
        have hih_f := ih false (Function.update ρ p (some false)) (hsub_card false)
        have hih_t := ih true (Function.update ρ p (some true)) (hsub_card true)
        have hsplit (F : (Fin k × Fin n → Bool) → ℝ) :
            (∑ x : Fin k × Fin n → Bool, if ρ.Agrees x then F x else 0) =
            (∑ x : Fin k × Fin n → Bool,
              if PartialAssign.Agrees (Function.update ρ p (some false)) x then F x else 0) +
            (∑ x : Fin k × Fin n → Bool,
              if PartialAssign.Agrees (Function.update ρ p (some true)) x then F x else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hag : ρ.Agrees x
          · have hf : PartialAssign.Agrees (Function.update ρ p (some false)) x ↔ x p = false := by
              rw [PartialAssign.agrees_update_iff]
              exact ⟨fun h => h.1, fun h => ⟨h, fun q b _ hq => hag q b hq⟩⟩
            have ht : PartialAssign.Agrees (Function.update ρ p (some true)) x ↔ x p = true := by
              rw [PartialAssign.agrees_update_iff]
              exact ⟨fun h => h.1, fun h => ⟨h, fun q b _ hq => hag q b hq⟩⟩
            simp only [hag, ↓reduceIte, if_congr hf rfl rfl, if_congr ht rfl rfl]
            cases x p <;> simp
          · have hnot_upd (b0 : Bool) :
                ¬ PartialAssign.Agrees (Function.update ρ p (some b0)) x := by
              rw [PartialAssign.agrees_update_iff]
              rintro ⟨_, h⟩
              apply hag
              intro q b hq
              by_cases hqp : q = p
              · subst hqp; rw [hρp] at hq; cases hq
              · exact h q b hqp hq
            simp only [hag, hnot_upd false, hnot_upd true, ↓reduceIte, add_zero]
        have hL := hsplit (fun x => (sampleProd D k x).toReal)
        have hR : (∑ x : Fin k × Fin n → Bool,
              if ρ.Agrees x then
                (sampleProd D k x).toReal *
                  if ofTotal (Cslib.parity n)
                    (fun i => x (((AlphabetDecisionTree.node p ch).eval x).1, i)) =
                    some ((AlphabetDecisionTree.node p ch).eval x).2 then 0 else 1
              else 0) =
            (∑ x : Fin k × Fin n → Bool,
              if PartialAssign.Agrees (Function.update ρ p (some false)) x then
                (sampleProd D k x).toReal *
                  if ofTotal (Cslib.parity n) (fun i => x (((ch false).eval x).1, i)) =
                    some ((ch false).eval x).2 then 0 else 1
              else 0) +
            (∑ x : Fin k × Fin n → Bool,
              if PartialAssign.Agrees (Function.update ρ p (some true)) x then
                (sampleProd D k x).toReal *
                  if ofTotal (Cslib.parity n) (fun i => x (((ch true).eval x).1, i)) =
                    some ((ch true).eval x).2 then 0 else 1
              else 0) := by
          rw [hsplit]
          congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
          · by_cases hag : PartialAssign.Agrees (Function.update ρ p (some false)) x
            · have hx : x p = false := hag p false (by simp)
              simp [hag, AlphabetDecisionTree.eval_node, hx]
            · simp [hag]
          · by_cases hag : PartialAssign.Agrees (Function.update ρ p (some true)) x
            · have hx : x p = true := hag p true (by simp)
              simp [hag, AlphabetDecisionTree.eval_node, hx]
            · simp [hag]
        rw [hL, hR]
        linarith
  have hroot := hind t PartialAssign.empty (by simpa [PartialAssign.empty_apply] using hd)
  have hsum1 : (∑ x : Fin k × Fin n → Bool,
      if PartialAssign.empty.Agrees x then (sampleProd D k x).toReal else 0) = 1 := by
    simp only [PartialAssign.agrees_empty, ↓reduceIte]
    exact Cslib.Probability.PMF.sum_toReal (sampleProd D k)
  rw [hsum1, mul_one] at hroot
  simpa [selectionError_eq, D] using hroot

/-- `Sel_{1/3}(XOR_n, mix P.d0 P.d1) ≥ n - 2` for Shaltiel's parity distribution (`n ≥ 3`). -/
theorem selComplexityAt_xorSelectionDist_ge {n : ℕ} (hn : 3 ≤ n) :
    n - 2 ≤ selComplexityAt (1 / 3 : ℝ) (ofTotal (Cslib.parity n))
      (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1) := by
  by_contra hlt
  push Not at hlt
  have hsupp : ∀ x ∈ (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1).support,
      (ofTotal (Cslib.parity n) x).isSome := fun _ _ => rfl
  have hle : selComplexityAt (1 / 3 : ℝ) (ofTotal (Cslib.parity n))
      (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1) ≤ n - 3 := by omega
  obtain ⟨k, _, t, hd, herr⟩ := (selComplexityAt_le_iff hsupp (by norm_num) _).mp hle
  have hge := selectionError_xorSelectionDist_ge hn t (by omega)
  linarith

/-- A 1-query tree querying coordinate `0` of sample `0` achieves error `99 / 200 = 1/2 - 1/200`
for both correlated distinguishing and selection on Shaltiel's parity distribution. -/
theorem one_query_xorSelectionDist {n : ℕ} (hn : 3 ≤ n) :
    selComplexityAt (1 / 2 - 1 / 200 : ℝ) (ofTotal (Cslib.parity n))
      (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1) ≤ 1 ∧
    corrComplexityAt (1 / 2 - 1 / 200 : ℝ) (xorSelectionDist n hn) ≤ 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let tCorr : AlphabetDecisionTree (Fin 1 × Fin n) Bool Bool :=
    .node ((0 : Fin 1), i0) fun b => .leaf b
  let tSel : AlphabetDecisionTree (Fin 1 × Fin n) Bool (Fin 1 × Bool) :=
    .node ((0 : Fin 1), i0) fun b => .leaf ((0 : Fin 1), b)
  -- Helper: under `d_b` of `xorSelectionDist`, `Pr[x i0 = b] = 101 / 200`.
  have hprob_eq (b : Bool) :
      (∑ x : Cslib.BitString n, xorCompWeight hn b x * if x i0 = b then 1 else 0) = 101 / 200 := by
    let S := Finset.univ.filter fun x : Cslib.BitString n =>
      x ⟨0, by omega⟩ = b ∧ x ⟨1, by omega⟩ = b ∧ Cslib.parity n x = b
    have hsub : ∑ x : Cslib.BitString n, xorCompWeight hn b x * (if x i0 = b then 1 else 0) =
        ∑ x ∈ S, xorCompWeight hn b x * (if x i0 = b then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      unfold xorCompWeight
      split_ifs with h1 h2
      · exfalso; apply hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1.2.symm.trans h2, h1.1⟩
      · simp
      · simp
      · simp
    rw [hsub]
    have hconst : ∀ x ∈ S, xorCompWeight hn b x * (if x i0 = b then 1 else 0) =
        (101 / 100 : ℝ) / (2 : ℝ) ^ (n - 2) := by
      intro x hx
      obtain ⟨_, h0, h1, hp⟩ := Finset.mem_filter.mp hx
      unfold xorCompWeight
      have heq : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := h0.trans h1.symm
      simp [hp, heq, h1, i0]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_parity_firstTwo_eq hn b b,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
      have hsub' : n - 2 = (n - 3) + 1 := by omega
      rw [hsub', pow_succ, mul_comm]
    rw [hpow]
    have hpos : (2 : ℝ) ^ (n - 3) ≠ 0 := by positivity
    field_simp [hpos]
    norm_num
  have hprob_ne (b : Bool) :
      (∑ x : Cslib.BitString n, xorCompWeight hn b x * if x i0 = b then 0 else 1) = 99 / 200 := by
    have hadd : (∑ x : Cslib.BitString n, xorCompWeight hn b x * if x i0 = b then 1 else 0) +
        (∑ x : Cslib.BitString n, xorCompWeight hn b x * if x i0 = b then 0 else 1) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ x : Cslib.BitString n,
          xorCompWeight hn b x * (if x i0 = b then 1 else 0) +
          xorCompWeight hn b x * (if x i0 = b then 0 else 1) = xorCompWeight hn b x := fun x => by
        split_ifs <;> ring
      simp_rw [h1]
      exact sum_xorCompWeight hn b
    linarith [hprob_eq b]
  let e1 : (Fin 1 × Fin n → Bool) ≃ Cslib.BitString n :=
    { toFun := fun y i => y (0, i)
      invFun := fun x p => x p.2
      left_inv := fun y => by funext ⟨j, i⟩; rw [Fin.eq_zero j]
      right_inv := fun _ => rfl }
  have hsp1 (d : PMF (Cslib.BitString n)) (x : Cslib.BitString n) :
      (sampleProd d 1 (e1.symm x)).toReal = (d x).toReal := by
    rw [sampleProd_apply_toReal]; simp [e1]
  have hd0_val (x : Cslib.BitString n) :
      ((xorSelectionDist n hn).d0 x).toReal = xorCompWeight hn false x := by
    change (ENNReal.ofReal (xorCompWeight hn false x)).toReal = _
    exact ENNReal.toReal_ofReal (xorCompWeight_nonneg hn false x)
  have hd1_val (x : Cslib.BitString n) :
      ((xorSelectionDist n hn).d1 x).toReal = xorCompWeight hn true x := by
    change (ENNReal.ofReal (xorCompWeight hn true x)).toReal = _
    exact ENNReal.toReal_ofReal (xorCompWeight_nonneg hn true x)
  constructor
  · have hsupp : ∀ x ∈ (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1).support,
        (ofTotal (Cslib.parity n) x).isSome := fun _ _ => rfl
    refine (selComplexityAt_le_iff hsupp (by norm_num) 1).mpr ⟨1, le_rfl, tSel, by simp [tSel], ?_⟩
    rw [selectionError_eq, ← Equiv.sum_comp e1.symm]
    have hrew : (∑ x : Cslib.BitString n,
          (sampleProd (mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1) 1
              (e1.symm x)).toReal *
            if ofTotal (Cslib.parity n) (fun i => e1.symm x ((tSel.eval (e1.symm x)).1, i)) =
              some (tSel.eval (e1.symm x)).2 then 0 else 1) =
        (1 / 2 : ℝ) * (∑ x : Cslib.BitString n, xorCompWeight hn false x *
            if x i0 = false then 0 else 1) +
        (1 / 2 : ℝ) * (∑ x : Cslib.BitString n, xorCompWeight hn true x *
            if x i0 = true then 0 else 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsp1, mix_apply_toReal, hd0_val, hd1_val]
      have hev : tSel.eval (e1.symm x) = (0, x i0) := by
        simp [tSel, e1, AlphabetDecisionTree.eval_node, AlphabetDecisionTree.eval_leaf]
      rw [hev]
      simp only [e1, Equiv.coe_fn_symm_mk, ofTotal_apply, Option.some.injEq]
      unfold xorCompWeight
      cases hp : Cslib.parity n x <;> cases hx0 : x i0 <;> simp <;> split_ifs <;> ring
    rw [hrew, hprob_ne false, hprob_ne true]
    norm_num
  · refine (corrComplexityAt_le_iff (by norm_num) (xorSelectionDist n hn) 1).mpr
      ⟨1, le_rfl, tCorr, by simp [tCorr], ?_⟩
    simp only [distinguishError_eq, acceptProb_eq_sum]
    rw [← Equiv.sum_comp e1.symm, ← Equiv.sum_comp e1.symm]
    have ha0 : (∑ x : Cslib.BitString n,
          (sampleProd (xorSelectionDist n hn).d0 1 (e1.symm x)).toReal *
            if tCorr.eval (e1.symm x) = true then 1 else 0) = 99 / 200 := by
      rw [← hprob_ne false]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsp1, hd0_val]
      have hev : tCorr.eval (e1.symm x) = x i0 := by
        simp [tCorr, e1, AlphabetDecisionTree.eval_node, AlphabetDecisionTree.eval_leaf]
      rw [hev]
      cases x i0 <;> simp
    have ha1 : (∑ x : Cslib.BitString n,
          (sampleProd (xorSelectionDist n hn).d1 1 (e1.symm x)).toReal *
            if tCorr.eval (e1.symm x) = true then 1 else 0) = 101 / 200 := by
      rw [← hprob_eq true]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsp1, hd1_val]
      have hev : tCorr.eval (e1.symm x) = x i0 := by
        simp [tCorr, e1, AlphabetDecisionTree.eval_node, AlphabetDecisionTree.eval_leaf]
      rw [hev]
    rw [ha0, ha1]
    norm_num

/-- `Corr_{1/3}(XOR_n, xorSelectionDist n hn) ≤ 40000` (a universal constant independent of `n`). -/
theorem corrComplexityAt_xorSelectionDist_le {n : ℕ} (hn : 3 ≤ n) :
    corrComplexityAt (1 / 3 : ℝ) (xorSelectionDist n hn) ≤ 40000 := by
  obtain ⟨k, hk, t, hd, herr⟩ :=
    (corrComplexityAt_le_iff (by norm_num) (xorSelectionDist n hn) 1).mp
      (one_query_xorSelectionDist hn).2
  obtain ⟨T, hTd, hTerr⟩ :=
    exists_amplified_kCorr (m := 40000) (δ := 1 / 200) t (by norm_num) herr
  have hexp_le : Real.exp (-2 * (40000 : ℝ) * (1 / 200 : ℝ) ^ 2) ≤ 1 / 3 := by
    have heq : (-2 : ℝ) * (40000 : ℝ) * (1 / 200 : ℝ) ^ 2 = -2 := by norm_num
    rw [heq, Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  refine (corrComplexityAt_le_iff (by norm_num) (xorSelectionDist n hn) 40000).mpr
    ⟨40000 * k, by omega, T, ?_, hTerr.trans hexp_le⟩
  exact hTd.trans (by omega)

/-- **Theorem 1.3 (Item 2)**: For every `n ≥ 3`, Shaltiel's distribution pair `P` for `XOR_n`
satisfies `Corr_{1/3}(XOR_n, P) ≤ 40000` while `Sel_{1/3}(XOR_n, mix P.d0 P.d1) ≥ n - 2`. -/
theorem theorem_1_3_item2 (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : DistPair (ofTotal (Cslib.parity n)),
      corrComplexityAt (1 / 3 : ℝ) P ≤ 40000 ∧
        n - 2 ≤ selComplexityAt (1 / 3 : ℝ) (ofTotal (Cslib.parity n)) (mix P.d0 P.d1) :=
  ⟨xorSelectionDist n hn, corrComplexityAt_xorSelectionDist_le hn,
   selComplexityAt_xorSelectionDist_ge hn⟩

/-- **Theorem 1.3 (Item 3 — Failure of error reduction for `Sel`)**: For every `n ≥ 3`, there is a
distribution `D` on `{0, 1}^n` such that `Sel_{1/2 - 1/200}(XOR_n, D) ≤ 1` while
`Sel_{1/3}(XOR_n, D) ≥ n - 2`. -/
theorem theorem_1_3_item3 (n : ℕ) (hn : 3 ≤ n) :
    ∃ D : PMF (Cslib.BitString n),
      selComplexityAt (1 / 2 - 1 / 200 : ℝ) (ofTotal (Cslib.parity n)) D ≤ 1 ∧
        n - 2 ≤ selComplexityAt (1 / 3 : ℝ) (ofTotal (Cslib.parity n)) D :=
  ⟨mix (xorSelectionDist n hn).d0 (xorSelectionDist n hn).d1,
   (one_query_xorSelectionDist hn).1,
   selComplexityAt_xorSelectionDist_ge hn⟩

end Papers.lipics_icalp_2020_9
