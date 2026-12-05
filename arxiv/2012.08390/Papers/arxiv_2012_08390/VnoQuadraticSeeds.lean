module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.PartialGeometry
public import Papers.arxiv_2012_08390.QuadraticFormSeeds

import Mathlib.Tactic.Ring

/-!
# Characteristic-3 Quadratic-Form Seed Graphs `VNO^+(4, 3)` and `VNO^-(4, 3)`

Strongly regular Cayley-difference graphs over `(𝔽₃)^4` and the `81`-clique partial geometry
criterion from Sections 3.8 and 3.9 of Ferdinand Ihringer, *Switching for Small Strongly Regular
Graphs* (`arXiv:2012.08390`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2012.08390».vnoPlusFourThreeGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_vnoPlusFourThreeGraph`: `VNO^+(4, 3)`
  (`SRG(81, 24, 9, 6)`).
- `Papers.«arxiv-2012.08390».vnoMinusFourThreeGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_vnoMinusFourThreeGraph`: `VNO^-(4, 3)`
  (`SRG(81, 30, 9, 12)`).
- `Papers.«arxiv-2012.08390».pg_5_5_2_has_eightyone_cliques`: `81`-clique necessary condition
  for a partial geometry of type `pg(5, 5, 2)`.
-/

public section

namespace Papers.arxiv_2012_08390

open Finset SimpleGraph

section VnoQuadraticGraphs

private lemma card_filter_fin_eq_countP_vno {n : ℕ} (P : Fin n → Bool) :
    #(Finset.univ.filter fun u : Fin n ↦ P u = true) = (List.finRange n).countP P := by
  change (Multiset.filter (fun u ↦ P u = true) (Multiset.ofList (List.finRange n))).card = _
  rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  congr 1

private lemma nat_mod_add_mul_left_vno (a b k : ℕ) (ha : a < k) : (a + k * b) % k = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma nat_div_add_mul_left_vno (a b k : ℕ) (ha : a < k) : (a + k * b) / k = b := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le a) ha
  rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ha, Nat.zero_add]

private def add9 (a b : Fin 9) : Fin 9 :=
  ⟨((a.1 % 3 + b.1 % 3) % 3) + 3 * (((a.1 / 3) + (b.1 / 3)) % 3), by omega⟩

private def pack9x2 (u : Fin 9 × Fin 9) : Fin 81 := ⟨u.1.1 + 9 * u.2.1, by omega⟩
private def unpack9x2 (n : Fin 81) : Fin 9 × Fin 9 := (⟨n.1 % 9, by omega⟩, ⟨n.1 / 9, by omega⟩)

private lemma unpack9x2_pack9x2 (u : Fin 9 × Fin 9) : unpack9x2 (pack9x2 u) = u := by
  ext
  · exact nat_mod_add_mul_left_vno u.1.1 u.2.1 9 u.1.2
  · exact nat_div_add_mul_left_vno u.1.1 u.2.1 9 u.1.2

private lemma pack9x2_unpack9x2 (n : Fin 81) : pack9x2 (unpack9x2 n) = n := by
  ext; dsimp only [pack9x2, unpack9x2]; rw [Nat.add_comm, Nat.div_add_mod n.1 9]

private def equiv9x2 : (Fin 9 × Fin 9) ≃ Fin 81 where
  toFun := pack9x2
  invFun := unpack9x2
  left_inv := unpack9x2_pack9x2
  right_inv := pack9x2_unpack9x2

private def fin81ToVec4 (n : Fin 81) (i : Fin 4) : ZMod 3 :=
  (((n.1 / 3 ^ i.1) % 3 : ℕ) : ZMod 3)

private def vec4ToFin81 (x : Fin 4 → ZMod 3) : Fin 81 :=
  ⟨(x 0).val + 3 * (x 1).val + 9 * ((x 2).val + 3 * (x 3).val),
    by have := ZMod.val_lt (x 0); have := ZMod.val_lt (x 1)
       have := ZMod.val_lt (x 2); have := ZMod.val_lt (x 3); omega⟩

private lemma vec4_block_lt {a b : ZMod 3} : a.val + 3 * b.val < 9 := by
  have := ZMod.val_lt a; have := ZMod.val_lt b; omega

private lemma unpack9x2_vec4ToFin81 (x : Fin 4 → ZMod 3) :
    unpack9x2 (vec4ToFin81 x) =
      (⟨(x 0).val + 3 * (x 1).val, vec4_block_lt⟩,
       ⟨(x 2).val + 3 * (x 3).val, vec4_block_lt⟩) := by
  let b0 : Fin 9 := ⟨(x 0).val + 3 * (x 1).val, vec4_block_lt⟩
  let b1 : Fin 9 := ⟨(x 2).val + 3 * (x 3).val, vec4_block_lt⟩
  have hpack : vec4ToFin81 x = pack9x2 (b0, b1) := by
    ext; dsimp only [vec4ToFin81, pack9x2, b0, b1]
  rw [hpack, unpack9x2_pack9x2]

private lemma fin81ToVec4_block (n : Fin 81) :
    (fun i : Fin 4 ↦ (fin81ToVec4 n i).val) = fun i : Fin 4 ↦
      let u := unpack9x2 n
      match i with
      | ⟨0, _⟩ => u.1.1 % 3
      | ⟨1, _⟩ => u.1.1 / 3
      | ⟨2, _⟩ => u.2.1 % 3
      | ⟨3, _⟩ => u.2.1 / 3 := by
  have hmod9_mod3 : ∀ k : ℕ, k % 3 = k % 9 % 3 := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 9, show 9 * (k / 9) = 3 * (3 * (k / 9)) by omega]
    rw [Nat.mul_add_mod]
  have hdiv3_mod3 : ∀ k : ℕ, k / 3 % 3 = k % 9 / 3 := fun k ↦ by
    have h9 := Nat.div_add_mod k 9
    have hd : k / 3 = 3 * (k / 9) + k % 9 / 3 := by
      conv_lhs => rw [← h9, show 9 * (k / 9) = 3 * (3 * (k / 9)) by omega]
      rw [Nat.mul_add_div (by decide)]
    rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k % 9 / 3 < 3)]
  have h0 : n.1 % 3 = (n.1 % 9) % 3 := hmod9_mod3 n.1
  have h1 : n.1 / 3 % 3 = n.1 % 9 / 3 := hdiv3_mod3 n.1
  have h3 : n.1 / 27 % 3 = (n.1 / 9) / 3 := by
    rw [show (27 : ℕ) = 9 * 3 by rfl, ← Nat.div_div_eq_div_mul]
    have hlt : n.1 / 9 < 9 := by have := n.2; omega
    exact Nat.mod_eq_of_lt (by omega)
  have hval_lt : ∀ k : ℕ, k % 3 < 3 := fun k ↦ Nat.mod_lt k (by decide)
  ext i
  fin_cases i
  · change (fin81ToVec4 n 0).val = n.1 % 9 % 3
    rw [fin81ToVec4, Fin.val_zero, pow_zero, Nat.div_one, ZMod.val_natCast (n := 3),
      Nat.mod_eq_of_lt (hval_lt _), h0]
  · change (fin81ToVec4 n 1).val = n.1 % 9 / 3
    rw [fin81ToVec4, Fin.val_one, pow_one, ZMod.val_natCast (n := 3),
      Nat.mod_eq_of_lt (hval_lt _), h1]
  · change (fin81ToVec4 n 2).val = n.1 / 9 % 3
    rw [fin81ToVec4, Fin.val_two, show (3 : ℕ) ^ 2 = 9 by rfl, ZMod.val_natCast (n := 3),
      Nat.mod_eq_of_lt (hval_lt _)]
  · change (fin81ToVec4 n 3).val = n.1 / 9 / 3
    rw [fin81ToVec4, show (3 : Fin 4).1 = 3 by rfl, show (3 : ℕ) ^ 3 = 27 by rfl,
      ZMod.val_natCast (n := 3), Nat.mod_eq_of_lt (hval_lt _), h3]

private lemma fin81ToVec4_left_inv (n : Fin 81) : vec4ToFin81 (fin81ToVec4 n) = n := by
  conv_rhs => rw [← pack9x2_unpack9x2 n]
  apply equiv9x2.symm.injective
  change unpack9x2 (vec4ToFin81 (fin81ToVec4 n)) = unpack9x2 (pack9x2 (unpack9x2 n))
  rw [unpack9x2_vec4ToFin81, unpack9x2_pack9x2]
  have hf := fin81ToVec4_block n
  have hf0 := congrFun hf 0; have hf1 := congrFun hf 1
  have hf2 := congrFun hf 2; have hf3 := congrFun hf 3
  dsimp only [unpack9x2] at hf0 hf1 hf2 hf3
  ext <;> dsimp only [unpack9x2]
  · rw [hf0, hf1]; omega
  · rw [hf2, hf3]; have := n.2; omega

private lemma fin81ToVec4_right_inv (x : Fin 4 → ZMod 3) : fin81ToVec4 (vec4ToFin81 x) = x := by
  have hblk := fin81ToVec4_block (vec4ToFin81 x)
  rw [unpack9x2_vec4ToFin81] at hblk
  ext i
  have h0 := ZMod.val_lt (x 0); have h1 := ZMod.val_lt (x 1)
  have h2 := ZMod.val_lt (x 2); have h3 := ZMod.val_lt (x 3)
  have hi := congrFun hblk i
  apply ZMod.val_injective
  rw [hi]
  fin_cases i
  · change ((x 0).val + 3 * (x 1).val) % 3 = (x 0).val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · change ((x 0).val + 3 * (x 1).val) / 3 = (x 1).val
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add]
  · change ((x 2).val + 3 * (x 3).val) % 3 = (x 2).val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · change ((x 2).val + 3 * (x 3).val) / 3 = (x 3).val
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h2, Nat.zero_add]

private def fin81EquivVec4 : Fin 81 ≃ (Fin 4 → ZMod 3) where
  toFun := fin81ToVec4
  invFun := vec4ToFin81
  left_inv := fin81ToVec4_left_inv
  right_inv := fin81ToVec4_right_inv

private def addNat81 (a b : ℕ) : ℕ :=
  let u := unpack9x2 ⟨a % 81, Nat.mod_lt _ (by decide)⟩
  let v := unpack9x2 ⟨b % 81, Nat.mod_lt _ (by decide)⟩
  (pack9x2 (add9 u.1 v.1, add9 u.2 v.2)).1

private lemma addNat81_lt (a b : Fin 81) : addNat81 a.1 b.1 < 81 := (pack9x2 _).2

private lemma addNat81_pack9x2 (u d : Fin 9 × Fin 9) :
    addNat81 (pack9x2 u).1 (pack9x2 d).1 = (pack9x2 (add9 u.1 d.1, add9 u.2 d.2)).1 := by
  dsimp only [addNat81]
  have ha : (⟨(pack9x2 u).1 % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) = pack9x2 u :=
    Fin.ext (Nat.mod_eq_of_lt (pack9x2 u).2)
  have hb : (⟨(pack9x2 d).1 % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) = pack9x2 d :=
    Fin.ext (Nat.mod_eq_of_lt (pack9x2 d).2)
  rw [ha, hb, unpack9x2_pack9x2, unpack9x2_pack9x2]

private lemma fin81ToVec4_add9_aux (u₀ v₀ : Fin 9) :
    (((add9 u₀ v₀).1 % 3 : ℕ) : ZMod 3) =
      ((u₀.1 % 3 : ℕ) : ZMod 3) + ((v₀.1 % 3 : ℕ) : ZMod 3) ∧
    (((add9 u₀ v₀).1 / 3 : ℕ) : ZMod 3) =
      ((u₀.1 / 3 : ℕ) : ZMod 3) + ((v₀.1 / 3 : ℕ) : ZMod 3) := by
  fin_cases u₀ <;> fin_cases v₀ <;> decide

private lemma fin81ToVec4_add (a b : Fin 81) :
    fin81ToVec4 ⟨addNat81 a.1 b.1, addNat81_lt a b⟩ = fin81ToVec4 a + fin81ToVec4 b := by
  have ha_mod : (⟨a.1 % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) = a :=
    Fin.ext (Nat.mod_eq_of_lt a.2)
  have hb_mod : (⟨b.1 % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) = b :=
    Fin.ext (Nat.mod_eq_of_lt b.2)
  let ua := unpack9x2 a; let ub := unpack9x2 b
  let sumU := (add9 ua.1 ub.1, add9 ua.2 ub.2)
  have hfin : (⟨addNat81 a.1 b.1, addNat81_lt a b⟩ : Fin 81) = pack9x2 sumU := by
    ext; dsimp only [addNat81, sumU, ua, ub]; rw [ha_mod, hb_mod]
  have hblkS := fin81ToVec4_block (pack9x2 sumU)
  rw [unpack9x2_pack9x2] at hblkS
  have hblkA := fin81ToVec4_block a
  have hblkB := fin81ToVec4_block b
  have h01 := fin81ToVec4_add9_aux ua.1 ub.1
  have h23 := fin81ToVec4_add9_aux ua.2 ub.2
  rw [hfin]
  ext i
  rw [Pi.add_apply, ← ZMod.natCast_zmod_val (fin81ToVec4 (pack9x2 sumU) i),
    ← ZMod.natCast_zmod_val (fin81ToVec4 a i), ← ZMod.natCast_zmod_val (fin81ToVec4 b i),
    congrFun hblkS i, congrFun hblkA i, congrFun hblkB i]
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h23.1
  · exact h23.2

private def cnt9 (g : Fin 9 → Fin 3) (d : Fin 9) (a b : Fin 3) : ℕ :=
  (List.finRange 9).countP fun u ↦ decide (g u = a ∧ g (add9 u d) = b)

private lemma cnt9_eq_card (g : Fin 9 → Fin 3) (d : Fin 9) (a b : Fin 3) :
    cnt9 g d a b = #(Finset.univ.filter fun u : Fin 9 ↦ g u = a ∧ g (add9 u d) = b) := by
  simp only [cnt9, ← card_filter_fin_eq_countP_vno, decide_eq_true_eq]

private def block2Sum (g₀ g₁ : Fin 9 → Fin 3) (d : Fin 9 × Fin 9) : ℕ :=
  ∑ a₀ : Fin 3, ∑ b₀ : Fin 3, cnt9 g₀ d.1 a₀ b₀ * cnt9 g₁ d.2 (1 - a₀) (1 - b₀)

private lemma card_block2_eq_sum (g₀ g₁ : Fin 9 → Fin 3) (d : Fin 9 × Fin 9) :
    #(Finset.univ.filter fun u : Fin 9 × Fin 9 ↦
        g₀ u.1 + g₁ u.2 = 1 ∧ g₀ (add9 u.1 d.1) + g₁ (add9 u.2 d.2) = 1) =
      block2Sum g₀ g₁ d := by
  let fiber (a₀ b₀ : Fin 3) : Finset (Fin 9 × Fin 9) :=
    (Finset.univ.filter fun u₀ : Fin 9 ↦ g₀ u₀ = a₀ ∧ g₀ (add9 u₀ d.1) = b₀) ×ˢ
    (Finset.univ.filter fun u₁ : Fin 9 ↦ g₁ u₁ = 1 - a₀ ∧ g₁ (add9 u₁ d.2) = 1 - b₀)
  have hunion : (Finset.univ.filter fun u : Fin 9 × Fin 9 ↦
      g₀ u.1 + g₁ u.2 = 1 ∧ g₀ (add9 u.1 d.1) + g₁ (add9 u.2 d.2) = 1) =
      (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion (fun t ↦ fiber t.1 t.2) := by
    ext ⟨u₀, u₁⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨g₀ u₀, g₀ (add9 u₀ d.1), ⟨rfl, rfl⟩, ?_, ?_⟩
      · rw [← h1]; abel
      · rw [← h2]; abel
    · rintro ⟨a₀, b₀, ⟨rfl, rfl⟩, h2A, h2B⟩
      exact ⟨by rw [h2A]; abel, by rw [h2B]; abel⟩
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))
      (fun t ↦ fiber t.1 t.2) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨u₀, u₁⟩ h1 h2
    simp only [fiber, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne; ext <;> simp only [← h1.1.1, ← h2.1.1, ← h1.1.2, ← h2.1.2]
  rw [hunion, Finset.card_biUnion hdisj]
  simp only [Fintype.sum_prod_type, fiber, Finset.card_product, ← cnt9_eq_card]
  rfl

private lemma isSRGWith_block2 (g₀ g₁ : Fin 9 → Fin 3)
    (p : ℕ → Bool)
    (hp_v : ∀ v : Fin 9 × Fin 9, p (pack9x2 v).1 = true ↔ g₀ v.1 + g₁ v.2 = 1)
    (hp0 : p (fin81EquivVec4.symm 0).1 = false)
    (hpneg : ∀ x : Fin 4 → ZMod 3, p (fin81EquivVec4.symm x).1 = true →
      p (fin81EquivVec4.symm (-x)).1 = true)
    [DecidableRel (cayleyPredGraph fin81EquivVec4 p hp0 hpneg).Adj]
    {k ℓ μ : ℕ}
    (hk : #(Finset.univ.filter fun a : Fin 81 ↦ p a.1 = true) = k)
    (hall : ∀ d : Fin 9 × Fin 9, d ≠ (0, 0) →
      block2Sum g₀ g₁ d = if g₀ d.1 + g₁ d.2 = 1 then ℓ else μ) :
    (cayleyPredGraph fin81EquivVec4 p hp0 hpneg).IsSRGWith 81 k ℓ μ := by
  refine isSRGWith_cayleyPredGraph_of_card fin81EquivVec4 addNat81 addNat81_lt fin81ToVec4_add
    p hp0 hpneg (by simp) hk ?_
  intro d hd0
  let u₀ := unpack9x2 d
  have hpack_d : pack9x2 u₀ = d := equiv9x2.right_inv d
  have hu₀ : u₀ ≠ (0, 0) := fun h0 ↦ hd0 (by
    have h1 := congrArg pack9x2 h0; rwa [hpack_d] at h1)
  have hbij : #(Finset.univ.filter fun a : Fin 81 ↦ p a.1 = true ∧ p (addNat81 a.1 d.1) = true) =
      #(Finset.univ.filter fun u : Fin 9 × Fin 9 ↦
        g₀ u.1 + g₁ u.2 = 1 ∧ g₀ (add9 u.1 u₀.1) + g₁ (add9 u.2 u₀.2) = 1) := by
    refine Finset.card_bij (fun a _ ↦ unpack9x2 a)
      (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ equiv9x2.symm.injective h)
      (fun u hu ↦ ⟨pack9x2 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [← hpack_d, addNat81_pack9x2]
        exact ⟨(hp_v u).mpr hu.1, (hp_v _).mpr hu.2⟩⟩, equiv9x2.left_inv u⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have ha1 := ha.1; have ha2 := ha.2
    rw [← pack9x2_unpack9x2 a, hp_v] at ha1
    rw [← pack9x2_unpack9x2 a, ← hpack_d, addNat81_pack9x2, hp_v] at ha2
    exact ⟨ha1, ha2⟩
  have hpd_iff : p d.1 = true ↔ g₀ u₀.1 + g₁ u₀.2 = 1 := by rw [← hpack_d, hp_v]
  rw [hbij, card_block2_eq_sum, hall u₀ hu₀]; simp only [hpd_iff]

private def qSumSq9 (u : Fin 9) : Fin 3 :=
  ⟨((u.1 % 3) * (u.1 % 3) + (u.1 / 3) * (u.1 / 3)) % 3, Nat.mod_lt _ (by decide)⟩

private def qDiffSq9 (u : Fin 9) : Fin 3 :=
  ⟨((u.1 % 3) * (u.1 % 3) + 2 * ((u.1 / 3) * (u.1 / 3))) % 3, Nat.mod_lt _ (by decide)⟩

private lemma qSumSq9_cases (d : Fin 9) (hd : d ≠ 0) : qSumSq9 d = 1 ∨ qSumSq9 d = 2 := by
  fin_cases d
  · exact False.elim (hd rfl)
  all_goals decide

private lemma qDiffSq9_cases (d : Fin 9) : qDiffSq9 d = 0 ∨ qDiffSq9 d = 1 ∨ qDiffSq9 d = 2 := by
  fin_cases d <;> decide

private lemma cnt9_qSumSq9_zero (a b : Fin 3) :
    cnt9 qSumSq9 0 a b = if a = b then (if a = 0 then 1 else 4) else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cnt9_qSumSq9_nz (d : Fin 9) (hd : d ≠ 0) (a b : Fin 3) :
    cnt9 qSumSq9 d a b =
      if qSumSq9 d = 1 then
        (if a = 0 then (if b = 1 then 1 else 0)
         else if a = 1 then (if b = 0 then 1 else if b = 1 then 1 else 2)
         else (if b = 0 then 0 else 2))
      else
        (if a = 0 then (if b = 2 then 1 else 0)
         else if a = 1 then (if b = 0 then 0 else 2)
         else (if b = 0 then 1 else if b = 1 then 2 else 1)) := by
  fin_cases d
  · exact False.elim (hd rfl)
  all_goals fin_cases a <;> fin_cases b <;> decide

private lemma cnt9_qDiffSq9_zero (a b : Fin 3) :
    cnt9 qDiffSq9 0 a b = if a = b then (if a = 0 then 5 else 2) else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cnt9_qDiffSq9_nz (d : Fin 9) (hd : d ≠ 0) (a b : Fin 3) :
    cnt9 qDiffSq9 d a b =
      if qDiffSq9 d = 0 then
        (if a = 0 then (if b = 0 then 3 else 1)
         else if a = 1 then (if b = 1 then 0 else 1)
         else (if b = 2 then 0 else 1))
      else if qDiffSq9 d = 1 then
        (if a = 0 then (if b = 1 then 1 else 2)
         else if a = 1 then (if b = 2 then 0 else 1)
         else (if b = 0 then 2 else 0))
      else
        (if a = 0 then (if b = 2 then 1 else 2)
         else if a = 1 then (if b = 0 then 2 else 0)
         else (if b = 1 then 0 else 1)) := by
  fin_cases d
  · exact False.elim (hd rfl)
  all_goals fin_cases a <;> fin_cases b <;> decide

private lemma block2_vnoPlus_eval (d : Fin 9 × Fin 9) (hd : d ≠ (0, 0)) :
    block2Sum qSumSq9 qSumSq9 d = if qSumSq9 d.1 + qSumSq9 d.2 = 1 then 9 else 6 := by
  rcases d with ⟨d₀, d₁⟩
  have hq0 : qSumSq9 0 = 0 := rfl
  rcases eq_or_ne d₀ 0 with rfl | hd₀ <;> rcases eq_or_ne d₁ 0 with rfl | hd₁
  · exact False.elim (hd rfl)
  · rcases qSumSq9_cases d₁ hd₁ with hq1 | hq1 <;>
      simp [block2Sum, Fin.sum_univ_three, cnt9_qSumSq9_zero, cnt9_qSumSq9_nz d₁ hd₁, hq0, hq1]
  · rcases qSumSq9_cases d₀ hd₀ with hq1 | hq1 <;>
      simp [block2Sum, Fin.sum_univ_three, cnt9_qSumSq9_zero, cnt9_qSumSq9_nz d₀ hd₀, hq0, hq1]
  · rcases qSumSq9_cases d₀ hd₀ with hq1 | hq1 <;>
      rcases qSumSq9_cases d₁ hd₁ with hq2 | hq2 <;>
      simp [block2Sum, Fin.sum_univ_three, cnt9_qSumSq9_nz d₀ hd₀, cnt9_qSumSq9_nz d₁ hd₁,
        hq1, hq2]

private lemma block2_vnoMinus_eval (d : Fin 9 × Fin 9) (hd : d ≠ (0, 0)) :
    block2Sum qDiffSq9 qSumSq9 d = if qDiffSq9 d.1 + qSumSq9 d.2 = 1 then 9 else 12 := by
  rcases d with ⟨d₀, d₁⟩
  have hqd0 : qDiffSq9 0 = 0 := rfl
  have hqs0 : qSumSq9 0 = 0 := rfl
  rcases eq_or_ne d₀ 0 with rfl | hd₀ <;> rcases eq_or_ne d₁ 0 with rfl | hd₁
  · exact False.elim (hd rfl)
  · rcases qSumSq9_cases d₁ hd₁ with hq1 | hq1 <;>
      simp [block2Sum, Fin.sum_univ_three, cnt9_qDiffSq9_zero, cnt9_qSumSq9_nz d₁ hd₁, hqd0, hq1]
  · rcases qDiffSq9_cases d₀ with hq1 | hq1 | hq1 <;>
      simp [block2Sum, Fin.sum_univ_three, cnt9_qDiffSq9_nz d₀ hd₀, cnt9_qSumSq9_zero, hqs0, hq1]
  · rcases qDiffSq9_cases d₀ with hq1 | hq1 | hq1 <;>
      rcases qSumSq9_cases d₁ hd₁ with hq2 | hq2 <;>
      simp [block2Sum, Fin.sum_univ_three, cnt9_qDiffSq9_nz d₀ hd₀, cnt9_qSumSq9_nz d₁ hd₁,
        hq1, hq2]

private lemma pack9x2_digit_eq (v : Fin 9 × Fin 9) :
    (pack9x2 v).1 % 3 = v.1.1 % 3 ∧ ((pack9x2 v).1 / 3) % 3 = v.1.1 / 3 ∧
    ((pack9x2 v).1 / 9) % 3 = v.2.1 % 3 ∧ ((pack9x2 v).1 / 27) % 3 = v.2.1 / 3 := by
  have hblk := fin81ToVec4_block (pack9x2 v)
  rw [unpack9x2_pack9x2] at hblk
  have hv : ∀ i : Fin 4, ((pack9x2 v).1 / 3 ^ i.1) % 3 = (fin81ToVec4 (pack9x2 v) i).val :=
    fun i ↦ by
      dsimp only [fin81ToVec4]
      rw [ZMod.val_natCast (n := 3), Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have h0 := (hv 0).trans (congrFun hblk 0)
  have h1 := (hv 1).trans (congrFun hblk 1)
  have h2 := (hv 2).trans (congrFun hblk 2)
  have h3 := (hv 3).trans (congrFun hblk 3)
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2,
    by simpa [show (3 : Fin 4).1 = 3 by rfl] using h3⟩

private lemma vec4ToFin81_digit_eq (x : Fin 4 → ZMod 3) :
    (vec4ToFin81 x).1 % 3 = (x 0).val ∧ ((vec4ToFin81 x).1 / 3) % 3 = (x 1).val ∧
    ((vec4ToFin81 x).1 / 9) % 3 = (x 2).val ∧ ((vec4ToFin81 x).1 / 27) % 3 = (x 3).val := by
  have hdec : ∀ i : Fin 4, ((vec4ToFin81 x).1 / 3 ^ i.1) % 3 = (x i).val := fun i ↦ by
    have hv := congrArg ZMod.val (congrFun (fin81ToVec4_right_inv x) i)
    dsimp only [fin81ToVec4] at hv
    rwa [ZMod.val_natCast (n := 3), Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hv
  exact ⟨by simpa using hdec 0, by simpa using hdec 1, by simpa using hdec 2,
    by simpa [show (3 : Fin 4).1 = 3 by rfl] using hdec 3⟩

private def vnoPlusPred (n : ℕ) : Bool :=
  let d0 := n % 3; let d1 := (n / 3) % 3; let d2 := (n / 9) % 3; let d3 := (n / 27) % 3
  decide ((d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3) % 3 = 1)

private lemma vnoPlusPred_pack (v : Fin 9 × Fin 9) :
    vnoPlusPred (pack9x2 v).1 = true ↔ qSumSq9 v.1 + qSumSq9 v.2 = 1 := by
  have hsum : qSumSq9 v.1 + qSumSq9 v.2 = 1 ↔
      (((v.1.1 % 3) * (v.1.1 % 3) + (v.1.1 / 3) * (v.1.1 / 3)) +
        ((v.2.1 % 3) * (v.2.1 % 3) + (v.2.1 / 3) * (v.2.1 / 3))) % 3 = 1 := by
    rw [qSumSq9, qSumSq9, Fin.ext_iff]
    change ((_ % 3 + _ % 3) % 3) = 1 ↔ _
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
  rcases pack9x2_digit_eq v with ⟨h0, h1, h2, h3⟩
  rw [vnoPlusPred, decide_eq_true_eq, h0, h1, h2, h3, Nat.add_assoc (_ + _), ← hsum]

private lemma card_vnoPlusPred :
    #(Finset.univ.filter fun a : Fin 81 ↦ vnoPlusPred a.1 = true) = 24 := by
  have hbij : #(Finset.univ.filter fun a : Fin 81 ↦ vnoPlusPred a.1 = true) =
      #(Finset.univ.filter fun v : Fin 9 × Fin 9 ↦ qSumSq9 v.1 + qSumSq9 v.2 = 1) :=
    Finset.card_bij (fun a _ ↦ unpack9x2 a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (vnoPlusPred_pack (unpack9x2 a)).mp (by
          rw [pack9x2_unpack9x2]; exact (Finset.mem_filter.mp ha).2)⟩)
      (fun _ _ _ _ h ↦ equiv9x2.symm.injective h)
      (fun v hv ↦ ⟨pack9x2 v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (vnoPlusPred_pack v).mpr (Finset.mem_filter.mp hv).2⟩, equiv9x2.left_inv v⟩)
  rw [hbij]
  have hsum : #(Finset.univ.filter fun v : Fin 9 × Fin 9 ↦ qSumSq9 v.1 + qSumSq9 v.2 = 1) =
      block2Sum qSumSq9 qSumSq9 (0, 0) := by
    have h0 : ∀ x : Fin 9, add9 x 0 = x := fun x ↦ by fin_cases x <;> rfl
    simpa [h0] using card_block2_eq_sum qSumSq9 qSumSq9 (0, 0)
  rw [hsum]
  simp [block2Sum, Fin.sum_univ_three, cnt9_qSumSq9_zero]

private lemma vnoPlusPred_eq_zmod (x : Fin 4 → ZMod 3) :
    vnoPlusPred (fin81EquivVec4.symm x).1 = true ↔
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  rcases vec4ToFin81_digit_eq x with ⟨hd0, hd1, hd2, hd3⟩
  change vnoPlusPred (vec4ToFin81 x).1 = true ↔ _
  simp only [vnoPlusPred, decide_eq_true_eq, hd0, hd1, hd2, hd3]
  have hval1 : (((((x 0).val * (x 0).val + (x 1).val * (x 1).val +
      (x 2).val * (x 2).val + (x 3).val * (x 3).val : ℕ) : ZMod 3)).val) =
      ((x 0).val * (x 0).val + (x 1).val * (x 1).val +
        (x 2).val * (x 2).val + (x 3).val * (x 3).val) % 3 := ZMod.val_natCast (n := 3) _
  have hz : (((x 0).val * (x 0).val + (x 1).val * (x 1).val +
      (x 2).val * (x 2).val + (x 3).val * (x 3).val : ℕ) : ZMod 3) =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    push_cast; simp_rw [ZMod.natCast_zmod_val, sq]
  rw [← hval1, hz]
  exact ⟨fun h ↦ ZMod.val_injective 3 (h.trans (by decide)),
    fun h ↦ (congrArg ZMod.val h).trans (by decide)⟩

private lemma neg_mem_vnoPlusPred :
    ∀ x : Fin 4 → ZMod 3, vnoPlusPred (fin81EquivVec4.symm x).1 = true →
      vnoPlusPred (fin81EquivVec4.symm (-x)).1 = true := by
  intro x hx; rw [vnoPlusPred_eq_zmod] at hx ⊢; simpa [neg_sq] using hx

private lemma vnoPlusPred_zero : vnoPlusPred (fin81EquivVec4.symm 0).1 = false := by
  have h0 : (fin81EquivVec4.symm 0).1 = 0 := by rfl
  simp [h0, vnoPlusPred]

/-- The quadratic-form graph `VNO^+(4, 3)` on `Fin 4 → ZMod 3`, joining `x` and `y` when
`Q^+(x - y) = (x - y)_0^2 + (x - y)_1^2 + (x - y)_2^2 + (x - y)_3^2 = 1`. -/
def vnoPlusFourThreeGraph : SimpleGraph (Fin 4 → ZMod 3) :=
  cayleyPredGraph fin81EquivVec4 vnoPlusPred vnoPlusPred_zero neg_mem_vnoPlusPred

/-- Polynomial adjacency characterization for `VNO^+(4, 3)`: `vnoPlusFourThreeGraph.Adj x y` iff
`(x - y)_0^2 + (x - y)_1^2 + (x - y)_2^2 + (x - y)_3^2 = 1`. -/
@[simp, grind =]
theorem vnoPlusFourThreeGraph_adj_iff (x y : Fin 4 → ZMod 3) :
    vnoPlusFourThreeGraph.Adj x y ↔
      (x - y) 0 ^ 2 + (x - y) 1 ^ 2 + (x - y) 2 ^ 2 + (x - y) 3 ^ 2 = 1 := by
  rw [vnoPlusFourThreeGraph, cayleyPredGraph_adj, vnoPlusPred_eq_zmod]

/-- Decidable adjacency instance for `vnoPlusFourThreeGraph`. -/
instance instDecidableRelVnoPlusFourThreeGraph : DecidableRel vnoPlusFourThreeGraph.Adj :=
  fun x y ↦ decidable_of_iff _ (vnoPlusFourThreeGraph_adj_iff x y).symm

/-- `VNO^+(4, 3)` is strongly regular with parameters `(81, 24, 9, 6)` (Section 3.8). -/
theorem isSRGWith_vnoPlusFourThreeGraph [hdec : DecidableRel vnoPlusFourThreeGraph.Adj] :
    vnoPlusFourThreeGraph.IsSRGWith 81 24 9 6 := by
  let : DecidableRel (cayleyPredGraph fin81EquivVec4 vnoPlusPred vnoPlusPred_zero
    neg_mem_vnoPlusPred).Adj := hdec
  exact isSRGWith_block2 qSumSq9 qSumSq9 vnoPlusPred vnoPlusPred_pack vnoPlusPred_zero
    neg_mem_vnoPlusPred card_vnoPlusPred block2_vnoPlus_eval

private def vnoMinusPred (n : ℕ) : Bool :=
  let d0 := n % 3; let d1 := (n / 3) % 3; let d2 := (n / 9) % 3; let d3 := (n / 27) % 3
  decide ((d0 * d0 + 2 * (d1 * d1) + d2 * d2 + d3 * d3) % 3 = 1)

private lemma vnoMinusPred_pack (v : Fin 9 × Fin 9) :
    vnoMinusPred (pack9x2 v).1 = true ↔ qDiffSq9 v.1 + qSumSq9 v.2 = 1 := by
  have hsum : qDiffSq9 v.1 + qSumSq9 v.2 = 1 ↔
      (((v.1.1 % 3) * (v.1.1 % 3) + 2 * ((v.1.1 / 3) * (v.1.1 / 3))) +
        ((v.2.1 % 3) * (v.2.1 % 3) + (v.2.1 / 3) * (v.2.1 / 3))) % 3 = 1 := by
    rw [qDiffSq9, qSumSq9, Fin.ext_iff]
    change ((_ % 3 + _ % 3) % 3) = 1 ↔ _
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
  rcases pack9x2_digit_eq v with ⟨h0, h1, h2, h3⟩
  rw [vnoMinusPred, decide_eq_true_eq, h0, h1, h2, h3, Nat.add_assoc (_ + _), ← hsum]

private lemma card_vnoMinusPred :
    #(Finset.univ.filter fun a : Fin 81 ↦ vnoMinusPred a.1 = true) = 30 := by
  have hbij : #(Finset.univ.filter fun a : Fin 81 ↦ vnoMinusPred a.1 = true) =
      #(Finset.univ.filter fun v : Fin 9 × Fin 9 ↦ qDiffSq9 v.1 + qSumSq9 v.2 = 1) :=
    Finset.card_bij (fun a _ ↦ unpack9x2 a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (vnoMinusPred_pack (unpack9x2 a)).mp (by
          rw [pack9x2_unpack9x2]; exact (Finset.mem_filter.mp ha).2)⟩)
      (fun _ _ _ _ h ↦ equiv9x2.symm.injective h)
      (fun v hv ↦ ⟨pack9x2 v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (vnoMinusPred_pack v).mpr (Finset.mem_filter.mp hv).2⟩, equiv9x2.left_inv v⟩)
  rw [hbij]
  have hsum : #(Finset.univ.filter fun v : Fin 9 × Fin 9 ↦ qDiffSq9 v.1 + qSumSq9 v.2 = 1) =
      block2Sum qDiffSq9 qSumSq9 (0, 0) := by
    have h0 : ∀ x : Fin 9, add9 x 0 = x := fun x ↦ by fin_cases x <;> rfl
    simpa [h0] using card_block2_eq_sum qDiffSq9 qSumSq9 (0, 0)
  rw [hsum]
  simp [block2Sum, Fin.sum_univ_three, cnt9_qDiffSq9_zero, cnt9_qSumSq9_zero]

private lemma vnoMinusPred_eq_zmod (x : Fin 4 → ZMod 3) :
    vnoMinusPred (fin81EquivVec4.symm x).1 = true ↔
      x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  rcases vec4ToFin81_digit_eq x with ⟨hd0, hd1, hd2, hd3⟩
  change vnoMinusPred (vec4ToFin81 x).1 = true ↔ _
  simp only [vnoMinusPred, decide_eq_true_eq, hd0, hd1, hd2, hd3]
  have hval1 : (((((x 0).val * (x 0).val + 2 * ((x 1).val * (x 1).val) +
      (x 2).val * (x 2).val + (x 3).val * (x 3).val : ℕ) : ZMod 3)).val) =
      ((x 0).val * (x 0).val + 2 * ((x 1).val * (x 1).val) +
        (x 2).val * (x 2).val + (x 3).val * (x 3).val) % 3 := ZMod.val_natCast (n := 3) _
  have hz : (((x 0).val * (x 0).val + 2 * ((x 1).val * (x 1).val) +
      (x 2).val * (x 2).val + (x 3).val * (x 3).val : ℕ) : ZMod 3) =
      x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    push_cast; simp_rw [ZMod.natCast_zmod_val, sq]
    have h2 : (2 : ZMod 3) = -1 := rfl
    rw [h2]; ring
  rw [← hval1, hz]
  exact ⟨fun h ↦ ZMod.val_injective 3 (h.trans (by decide)),
    fun h ↦ (congrArg ZMod.val h).trans (by decide)⟩

private lemma neg_mem_vnoMinusPred :
    ∀ x : Fin 4 → ZMod 3, vnoMinusPred (fin81EquivVec4.symm x).1 = true →
      vnoMinusPred (fin81EquivVec4.symm (-x)).1 = true := by
  intro x hx; rw [vnoMinusPred_eq_zmod] at hx ⊢; simpa [neg_sq] using hx

private lemma vnoMinusPred_zero : vnoMinusPred (fin81EquivVec4.symm 0).1 = false := by
  have h0 : (fin81EquivVec4.symm 0).1 = 0 := by rfl
  simp [h0, vnoMinusPred]

/-- The quadratic-form graph `VNO^-(4, 3)` on `Fin 4 → ZMod 3`, joining `x` and `y` when
`Q^-(x - y) = (x - y)_0^2 - (x - y)_1^2 + (x - y)_2^2 + (x - y)_3^2 = 1`. -/
def vnoMinusFourThreeGraph : SimpleGraph (Fin 4 → ZMod 3) :=
  cayleyPredGraph fin81EquivVec4 vnoMinusPred vnoMinusPred_zero neg_mem_vnoMinusPred

/-- Polynomial adjacency characterization for `VNO^-(4, 3)`: `vnoMinusFourThreeGraph.Adj x y` iff
`(x - y)_0^2 - (x - y)_1^2 + (x - y)_2^2 + (x - y)_3^2 = 1`. -/
@[simp, grind =]
theorem vnoMinusFourThreeGraph_adj_iff (x y : Fin 4 → ZMod 3) :
    vnoMinusFourThreeGraph.Adj x y ↔
      (x - y) 0 ^ 2 - (x - y) 1 ^ 2 + (x - y) 2 ^ 2 + (x - y) 3 ^ 2 = 1 := by
  rw [vnoMinusFourThreeGraph, cayleyPredGraph_adj, vnoMinusPred_eq_zmod]

/-- Decidable adjacency instance for `vnoMinusFourThreeGraph`. -/
instance instDecidableRelVnoMinusFourThreeGraph : DecidableRel vnoMinusFourThreeGraph.Adj :=
  fun x y ↦ decidable_of_iff _ (vnoMinusFourThreeGraph_adj_iff x y).symm

/-- `VNO^-(4, 3)` is strongly regular with parameters `(81, 30, 9, 12)` (Section 3.9). -/
theorem isSRGWith_vnoMinusFourThreeGraph [hdec : DecidableRel vnoMinusFourThreeGraph.Adj] :
    vnoMinusFourThreeGraph.IsSRGWith 81 30 9 12 := by
  let : DecidableRel (cayleyPredGraph fin81EquivVec4 vnoMinusPred vnoMinusPred_zero
    neg_mem_vnoMinusPred).Adj := hdec
  exact isSRGWith_block2 qDiffSq9 qSumSq9 vnoMinusPred vnoMinusPred_pack vnoMinusPred_zero
    neg_mem_vnoMinusPred card_vnoMinusPred block2_vnoMinus_eval

/-- Any partial geometry of type `pg(5, 5, 2)` has `81` cliques of size `6` in its collinearity
graph that pairwise intersect in at most one vertex (Section 3.9). -/
theorem pg_5_5_2_has_eightyone_cliques {P L : Type*} [DecidableEq P] [Fintype L]
    (blocks : L → Finset P) [BlockIncidence.IsPartialGeometry blocks 5 5 2] :
    ∃ 𝒞 : Finset (Finset P),
      𝒞.card = 81 ∧
      (∀ C ∈ 𝒞, (BlockIncidence.collinearityGraph blocks).IsNClique 6 C) ∧
      ∀ ⦃C₁ : Finset P⦄, C₁ ∈ 𝒞 → ∀ ⦃C₂ : Finset P⦄, C₂ ∈ 𝒞 → C₁ ≠ C₂ →
        (C₁ ∩ C₂).card ≤ 1 := by
  simpa using
    BlockIncidence.IsPartialGeometry.exists_cliques_pairwise_inter_le_one
      (blocks := blocks) (s := 5) (t := 5) (α := 2) (by decide)

end VnoQuadraticGraphs

end Papers.arxiv_2012_08390
