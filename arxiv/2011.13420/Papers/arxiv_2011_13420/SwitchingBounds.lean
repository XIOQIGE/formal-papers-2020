module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.ConfigurationModel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

/-!
# Switching Lower Bounds for Simplicity in the Regular Configuration Model

Elementary $2$-switch proof of the explicit simplicity probability lower bound for Bollobás's
configuration model `RegularPairing n d`:

- Level sets `pairingLevel n d ℓ m` of pairings with `ℓ` self-loops and `m` excess parallel edges.
- Loop-switching inequality `card_pairingLevel_loop_le`: `ℓ * |P(ℓ, m)| ≤ d * |P(ℓ - 1, m)|`.
- Parallel-edge switching inequality `card_pairingLevel_par_le`:
  `m * |P(0, m)| ≤ d^2 * |P(0, m - 1)|`.
- Iterated switching bound `card_pairingLevel_le` and explicit simplicity lower bound
  `simple_pairing_prob_ge`: `Pr[IsSimplePairing] ≥ (1 / 2) * exp (-d - d^2)` for all `1 ≤ d`,
  `48 * d ≤ n`, and `2 ∣ n * d`, yielding `nonempty_regularGraph`.
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph
open scoped BigOperators

/-- Set of pairings with exactly `ℓ` self-loops and `m` excess parallel edges. -/
def pairingLevel (n d ℓ m : ℕ) : Finset (RegularPairing n d) :=
  Finset.univ.filter fun P : RegularPairing n d ↦ loopCount P = ℓ ∧ excessMult P = m

/-- Number of half-edges belonging to parallel edges (`edgeMult ≥ 2`) is at most
`4 * excessMult P`. -/
private theorem card_parallel_halfEdges_le {n d : ℕ} (P : RegularPairing n d) :
    (Finset.univ.filter fun x : Fin n × Fin d ↦
      (P.1 x).1 ≠ x.1 ∧ 2 ≤ edgeMult P x.1 (P.1 x).1).card ≤ 4 * excessMult P := by
  have hpart :
      (Finset.univ.filter fun x : Fin n × Fin d ↦
        (P.1 x).1 ≠ x.1 ∧ 2 ≤ edgeMult P x.1 (P.1 x).1).card =
      ∑ u : Fin n, ∑ v : Fin n,
        if u ≠ v ∧ 2 ≤ edgeMult P u v then edgeMult P u v else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsplit :
        (∑ a : Fin d, if (P.1 (u, a)).1 ≠ u ∧ 2 ≤ edgeMult P u (P.1 (u, a)).1 then 1 else 0) =
        ∑ v : Fin n, ∑ a : Fin d,
          if (P.1 (u, a)).1 = v ∧ u ≠ v ∧ 2 ≤ edgeMult P u v then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (P.1 (u, a)).1]
      · by_cases h1 : (P.1 (u, a)).1 ≠ u ∧ 2 ≤ edgeMult P u (P.1 (u, a)).1
        · simp [h1, h1.1.symm]
        · have hnot : ¬ (u ≠ (P.1 (u, a)).1 ∧ 2 ≤ edgeMult P u (P.1 (u, a)).1) := by
            rintro ⟨hne, hm⟩; exact h1 ⟨hne.symm, hm⟩
          simp [h1, hnot]
      · intro v _ hv; simp [Ne.symm hv]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hsplit]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : u ≠ v ∧ 2 ≤ edgeMult P u v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      have h2 := h.2
      rw [edgeMult_eq] at h2 ⊢; rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [h.1, h2]
    · simp [h]
  rw [hpart]
  have hsym :
      (∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ 2 ≤ edgeMult P u v then edgeMult P u v else 0) =
      2 * ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ 2 ≤ edgeMult P u v then edgeMult P u v else 0 := by
    have hgt :
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ 2 ≤ edgeMult P u v then edgeMult P u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if v < u ∧ 2 ≤ edgeMult P u v then edgeMult P u v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [edgeMult_comm]
    rw [two_mul]
    conv_rhs => rhs; rw [hgt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hlt : u < v
    · have hgt' : ¬ v < u := not_lt.mpr hlt.le
      have hne : u ≠ v := ne_of_lt hlt
      by_cases hm : 2 ≤ edgeMult P u v <;> simp [hlt, hgt', hne, hm]
    · by_cases hgt' : v < u
      · have hne : u ≠ v := ne_of_gt hgt'
        by_cases hm : 2 ≤ edgeMult P u v <;> simp [hlt, hgt', hne, hm]
      · have heq : u = v := le_antisymm (not_lt.mp hgt') (not_lt.mp hlt)
        simp [heq]
  rw [hsym, excessMult_eq]
  have hle :
      (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ 2 ≤ edgeMult P u v then edgeMult P u v else 0) ≤
      2 * ∑ u : Fin n, ∑ v : Fin n, if u < v then edgeMult P u v - 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hlt : u < v
    · by_cases hm : 2 ≤ edgeMult P u v
      · simp only [hlt, hm, and_self, ↓reduceIte]; omega
      · simp only [hlt, hm, and_false, ↓reduceIte]; omega
    · simp [hlt]
  omega

/-- Number of half-edges whose own vertex or partner's vertex lies in `S : Finset (Fin n)`
is at most `2 * S.card * d`. -/
private theorem card_incident_halfEdges_le {n d : ℕ} (P : RegularPairing n d) (S : Finset (Fin n)) :
    (Finset.univ.filter fun x : Fin n × Fin d ↦ x.1 ∈ S ∨ (P.1 x).1 ∈ S).card ≤
      2 * S.card * d := by
  let A := Finset.univ.filter fun x : Fin n × Fin d ↦ x.1 ∈ S
  let B := Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 ∈ S
  have hsub : (Finset.univ.filter fun x : Fin n × Fin d ↦ x.1 ∈ S ∨ (P.1 x).1 ∈ S) ⊆ A ∪ B := by
    intro x hx
    rw [Finset.mem_union]
    rcases (Finset.mem_filter.mp hx).2 with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hA : A.card = S.card * d := by
    have hprod : A = S ×ˢ (Finset.univ : Finset (Fin d)) := by ext ⟨u, a⟩; simp [A]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = A.card := by
    refine Finset.card_bij (fun x _ ↦ P.1 x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · intro x₁ _ x₂ _ h; exact P.1.injective h
    · intro y hy
      refine ⟨P.1 y, ?_, P.2.1 y⟩
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, by rw [P.2.1]; exact hy.2⟩
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ = 2 * S.card * d := by rw [hB, hA]; ring

/-- Closed $1$-neighborhood of a vertex `u` in `P : RegularPairing n d` has size at most `d + 1`. -/
private def pairingClosedNbr {n d : ℕ} (P : RegularPairing n d) (u : Fin n) : Finset (Fin n) :=
  insert u (Finset.univ.image fun a : Fin d ↦ (P.1 (u, a)).1)

private theorem card_pairingClosedNbr_le {n d : ℕ} (P : RegularPairing n d) (u : Fin n) :
    (pairingClosedNbr P u).card ≤ d + 1 := by
  calc (pairingClosedNbr P u).card
      ≤ (Finset.univ.image fun a : Fin d ↦ (P.1 (u, a)).1).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin d)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = d + 1 := by simp

private theorem mem_pairingClosedNbr_of_edgeMult_pos {n d : ℕ} (P : RegularPairing n d)
    {u v : Fin n} (h : 0 < edgeMult P u v) : v ∈ pairingClosedNbr P u := by
  rw [edgeMult_eq] at h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h
  have hv : (P.1 (u, a)).1 = v := (Finset.mem_filter.mp ha).2
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hv⟩)

/-- Effect of `switchPairing` on `loopCount` and `excessMult` when switching a loop at `u`
with a clean edge `{x₂, y₂}` completely outside `pairingClosedNbr P u`. -/
private theorem switchPairing_loop_counts {n d : ℕ} (P : RegularPairing n d)
    {x₁ x₂ : Fin n × Fin d}
    (hloop : (P.1 x₁).1 = x₁.1)
    (hclean_nl : (P.1 x₂).1 ≠ x₂.1)
    (hclean_mult : edgeMult P x₂.1 (P.1 x₂).1 = 1)
    (hx₂_far : x₂.1 ∉ pairingClosedNbr P x₁.1)
    (hy₂_far : (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1) :
    let h12 : x₁ ≠ x₂ := fun h ↦ hx₂_far (h ▸ Finset.mem_insert_self _ _)
    let h12' : x₁ ≠ P.1 x₂ := fun h ↦ hy₂_far (h ▸ Finset.mem_insert_self _ _)
    let P' := switchPairing P x₁ x₂ h12 h12'
    loopCount P' = loopCount P - 1 ∧ excessMult P' = excessMult P := by
  intro h12 h12' P'
  set u := x₁.1
  set v := x₂.1
  set w := (P.1 x₂).1
  have huv : u ≠ v := fun h ↦ hx₂_far (by rw [← h]; exact Finset.mem_insert_self _ _)
  have huw : u ≠ w := fun h ↦ hy₂_far (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hvw : v ≠ w := hclean_nl.symm
  have hmult_uv0 : edgeMult P u v = 0 := by
    by_contra h0; exact hx₂_far (mem_pairingClosedNbr_of_edgeMult_pos P (Nat.pos_of_ne_zero h0))
  have hmult_uw0 : edgeMult P u w = 0 := by
    by_contra h0; exact hy₂_far (mem_pairingClosedNbr_of_edgeMult_pos P (Nat.pos_of_ne_zero h0))
  have hy1x1 : P.1 x₁ ≠ x₁ := P.2.2 x₁
  have hy2x2 : P.1 x₂ ≠ x₂ := P.2.2 x₂
  have hy1x2 : P.1 x₁ ≠ x₂ := fun h ↦ h12' (by rw [← h, P.2.1])
  have hy1y2 : P.1 x₁ ≠ P.1 x₂ := fun h ↦ h12 (P.1.injective h)
  have hloop_eq : loopCount P' = loopCount P - 1 := by
    have h1 := loopHalfEdges_eq_two_mul_loopCount P
    have h2 := loopHalfEdges_eq_two_mul_loopCount P'
    rw [loopHalfEdges_eq] at h1 h2
    let L := Finset.univ.filter fun z : Fin n × Fin d ↦ (P.1 z).1 = z.1
    let L' := Finset.univ.filter fun z : Fin n × Fin d ↦ (P'.1 z).1 = z.1
    have hx₁_mem : x₁ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloop⟩
    have hy₁_mem : P.1 x₁ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [P.2.1, hloop]⟩
    have hL' : L' = (L.erase x₁).erase (P.1 x₁) := by
      ext z
      simp only [L, L', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, P',
        switchPairing_apply]
      by_cases hz1 : z = x₁
      · subst hz1
        simp only [↓reduceIte]
        exact ⟨fun h ↦ absurd h huv.symm, fun h ↦ absurd rfl h.2.1⟩
      · by_cases hz2 : z = x₂
        · subst hz2
          simp only [hz1, ↓reduceIte]
          exact ⟨fun h ↦ absurd h huv, fun ⟨_, _, h⟩ ↦ absurd h hclean_nl⟩
        · by_cases hz3 : z = P.1 x₁
          · subst hz3
            simp only [hz1, hz2, ↓reduceIte]
            exact ⟨fun h ↦ absurd (h.trans hloop) huw.symm, fun h ↦ absurd rfl h.1⟩
          · by_cases hz4 : z = P.1 x₂
            · subst hz4
              simp only [hz1, hz2, hz3, ↓reduceIte]
              refine ⟨fun h ↦ absurd (hloop.symm.trans h) huw, fun ⟨_, _, h⟩ ↦ ?_⟩
              rw [P.2.1] at h; exact absurd h hvw
            · simp only [hz1, hz2, hz3, hz4, ↓reduceIte]
              exact ⟨fun h ↦ ⟨hz3, hz1, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    have hcardL' : L'.card = L.card - 2 := by
      rw [hL', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy1x1, hy₁_mem⟩),
        Finset.card_erase_of_mem hx₁_mem]
      omega
    have hge2 : 2 ≤ L.card := by
      have hsub : ({x₁, P.1 x₁} : Finset _) ⊆ L := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc 2 = ({x₁, P.1 x₁} : Finset _).card := (Finset.card_pair hy1x1.symm).symm
        _ ≤ L.card := Finset.card_le_card hsub
    change L'.card = 2 * loopCount P' at h2
    change L.card = 2 * loopCount P at h1
    omega
  have hmult_pred : ∀ a b : Fin n, a ≠ b → edgeMult P' a b - 1 = edgeMult P a b - 1 := by
    intro a b hab
    have hcase : ∀ (a b : Fin n), a ≠ b →
        (edgeMult P' a b = edgeMult P a b) ∨ (edgeMult P' a b ≤ 1 ∧ edgeMult P a b ≤ 1) := by
      intro a b hab
      by_cases h1 : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · right
        have hP0 : edgeMult P a b = 0 := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hmult_uv0
          · rw [edgeMult_comm]; exact hmult_uv0
        have hP'1 : edgeMult P' a b ≤ 1 := by
          suffices edgeMult P' u v ≤ 1 by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · rw [edgeMult_comm]; exact this
          rw [edgeMult_eq, Finset.card_le_one]
          intro c₁ hc₁ c₂ hc₂
          have hq : ∀ c : Fin d, (P'.1 (u, c)).1 = v → c = x₁.2 := by
            intro c hc
            simp only [P', switchPairing_apply] at hc
            by_cases hcz1 : (u, c) = x₁
            · exact show (u, c).2 = x₁.2 from congrArg Prod.snd hcz1
            · have hcz2 : (u, c) ≠ x₂ := fun h ↦ huv (show (u, c).1 = x₂.1 from congrArg Prod.fst h)
              have hcz4 : (u, c) ≠ P.1 x₂ :=
                fun h ↦ huw (show (u, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)
              by_cases hcz3 : (u, c) = P.1 x₁
              · simp only [hcz1, hcz2, ↓reduceIte] at hc
                simp only [hcz3, ↓reduceIte] at hc
                exact absurd hc hvw.symm
              · simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte] at hc
                have hpos : 0 < edgeMult P u v := by
                  rw [edgeMult_eq]
                  exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
                omega
          exact (hq c₁ (Finset.mem_filter.mp hc₁).2).trans
            (hq c₂ (Finset.mem_filter.mp hc₂).2).symm
        omega
      · by_cases h2 : (a = u ∧ b = w) ∨ (a = w ∧ b = u)
        · right
          have hP0 : edgeMult P a b = 0 := by
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmult_uw0
            · rw [edgeMult_comm]; exact hmult_uw0
          have hP'1 : edgeMult P' a b ≤ 1 := by
            suffices edgeMult P' u w ≤ 1 by
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact this
              · rw [edgeMult_comm]; exact this
            rw [edgeMult_eq, Finset.card_le_one]
            intro c₁ hc₁ c₂ hc₂
            have hq : ∀ c : Fin d, (P'.1 (u, c)).1 = w → c = (P.1 x₁).2 := by
              intro c hc
              simp only [P', switchPairing_apply] at hc
              by_cases hcz1 : (u, c) = x₁
              · simp only [hcz1, ↓reduceIte] at hc; exact absurd hc hvw
              · have hcz2 : (u, c) ≠ x₂ :=
                  fun h ↦ huv (show (u, c).1 = x₂.1 from congrArg Prod.fst h)
                have hcz4 : (u, c) ≠ P.1 x₂ :=
                  fun h ↦ huw (show (u, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)
                by_cases hcz3 : (u, c) = P.1 x₁
                · exact show (u, c).2 = (P.1 x₁).2 from congrArg Prod.snd hcz3
                · simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte] at hc
                  have hpos : 0 < edgeMult P u w := by
                    rw [edgeMult_eq]
                    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
                  omega
            exact (hq c₁ (Finset.mem_filter.mp hc₁).2).trans
              (hq c₂ (Finset.mem_filter.mp hc₂).2).symm
          omega
        · by_cases h3 : (a = v ∧ b = w) ∨ (a = w ∧ b = v)
          · right
            have hP1 : edgeMult P a b = 1 := by
              rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hclean_mult
              · rw [edgeMult_comm]; exact hclean_mult
            have hP'0 : edgeMult P' a b = 0 := by
              suffices edgeMult P' v w = 0 by
                rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact this
                · rw [edgeMult_comm]; exact this
              rw [edgeMult_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro c _ hc
              simp only [P', switchPairing_apply] at hc
              have hcz1 : (v, c) ≠ x₁ :=
                fun h ↦ huv.symm (show (v, c).1 = x₁.1 from congrArg Prod.fst h)
              have hcz3 : (v, c) ≠ P.1 x₁ := fun h ↦
                huv.symm ((show (v, c).1 = (P.1 x₁).1 from congrArg Prod.fst h).trans hloop)
              have hcz4 : (v, c) ≠ P.1 x₂ :=
                fun h ↦ hvw (show (v, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)
              by_cases hcz2 : (v, c) = x₂
              · simp only [hcz1, ↓reduceIte] at hc
                simp only [hcz2, ↓reduceIte] at hc
                exact huw hc
              · simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte] at hc
                have hne : c ≠ x₂.2 := fun h ↦ hcz2 (Prod.ext rfl h)
                let T := Finset.univ.filter fun c' : Fin d ↦ (P.1 (v, c')).1 = w
                have hle1 : T.card ≤ 1 := by
                  have hT : T.card = edgeMult P v w := (edgeMult_eq P v w).symm
                  omega
                have hc_mem : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
                have hx2_mem : x₂.2 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                exact hne (Finset.card_le_one.mp hle1 c hc_mem x₂.2 hx2_mem)
            omega
          · left
            rw [edgeMult_eq, edgeMult_eq]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P', switchPairing_apply]
            by_cases hcz1 : (a, c) = x₁
            · have hau : a = u := show (a, c).1 = x₁.1 from congrArg Prod.fst hcz1
              have hbv : b ≠ v := fun h ↦ h1 (Or.inl ⟨hau, h⟩)
              simp only [hcz1, ↓reduceIte]
              exact ⟨fun h ↦ absurd h.symm hbv,
                fun h ↦ absurd (hau.trans (hloop.symm.trans h)) hab⟩
            · by_cases hcz2 : (a, c) = x₂
              · have hav : a = v := show (a, c).1 = x₂.1 from congrArg Prod.fst hcz2
                have hbu : b ≠ u := fun h ↦ h1 (Or.inr ⟨hav, h⟩)
                have hbw : b ≠ w := fun h ↦ h3 (Or.inl ⟨hav, h⟩)
                simp only [hcz1, ↓reduceIte]
                simp only [hcz2, ↓reduceIte]
                exact ⟨fun h ↦ absurd h.symm hbu, fun h ↦ absurd h.symm hbw⟩
              · by_cases hcz3 : (a, c) = P.1 x₁
                · have hau : a = u :=
                    (show (a, c).1 = (P.1 x₁).1 from congrArg Prod.fst hcz3).trans hloop
                  have hbw : b ≠ w := fun h ↦ h2 (Or.inl ⟨hau, h⟩)
                  simp only [hcz1, hcz2, ↓reduceIte]
                  simp only [hcz3, ↓reduceIte]
                  exact ⟨fun h ↦ absurd h.symm hbw,
                    fun h ↦ by rw [P.2.1] at h; exact absurd (hau.trans h) hab⟩
                · by_cases hcz4 : (a, c) = P.1 x₂
                  · have haw : a = w := show (a, c).1 = (P.1 x₂).1 from congrArg Prod.fst hcz4
                    have hbu : b ≠ u := fun h ↦ h2 (Or.inr ⟨haw, h⟩)
                    have hbv : b ≠ v := fun h ↦ h3 (Or.inr ⟨haw, h⟩)
                    simp only [hcz1, hcz2, hcz3, ↓reduceIte]
                    simp only [hcz4, ↓reduceIte]
                    exact ⟨fun h ↦ absurd (hloop.symm.trans h).symm hbu,
                      fun h ↦ by rw [P.2.1] at h; exact absurd h.symm hbv⟩
                  · simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte]
    rcases hcase a b hab with heq | ⟨h1, h2⟩
    · rw [heq]
    · omega
  refine ⟨hloop_eq, ?_⟩
  rw [excessMult_eq, excessMult_eq]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hab
  · exact hmult_pred a b (ne_of_lt hab)
  · rfl

/-- Loop-switching inequality: for `ℓ + 2 * m ≤ n * d / 8`, `48 * d ≤ n`, `1 ≤ d`,
`ℓ * |P(ℓ, m)| ≤ d * |P(ℓ - 1, m)|`. -/
theorem card_pairingLevel_loop_le {n d ℓ m : ℕ} (hd : 1 ≤ d) (hn : 48 * d ≤ n)
    (hbound : ℓ + 2 * m ≤ n * d / 8) :
    ℓ * (pairingLevel n d ℓ m).card ≤ d * (pairingLevel n d (ℓ - 1) m).card := by
  classical
  let GoodPair (P : RegularPairing n d) (x₁ x₂ : Fin n × Fin d) : Prop :=
    (P.1 x₁).1 = x₁.1 ∧ x₁.2 < (P.1 x₁).2 ∧
    (P.1 x₂).1 ≠ x₂.1 ∧ edgeMult P x₂.1 (P.1 x₂).1 = 1 ∧
    x₂.1 ∉ pairingClosedNbr P x₁.1 ∧ (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1
  let R (P P' : RegularPairing n d) : Prop :=
    ∃ (x₁ x₂ : Fin n × Fin d) (hg : GoodPair P x₁ x₂),
      P' = switchPairing P x₁ x₂
        (fun h ↦ hg.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _))
        (fun h ↦ hg.2.2.2.2.2 (h ▸ Finset.mem_insert_self _ _))
  have hforw : ∀ P ∈ pairingLevel n d ℓ m,
      ℓ * (n * d / 2) ≤ ((pairingLevel n d (ℓ - 1) m).filter fun P' ↦ R P P').card := by
    intro P hP
    obtain ⟨hPl, hPm⟩ := (Finset.mem_filter.mp hP).2
    let GoodSet := Finset.univ.filter fun p : (Fin n × Fin d) × (Fin n × Fin d) ↦
      GoodPair P p.1 p.2
    have hinj :
        GoodSet.card ≤ ((pairingLevel n d (ℓ - 1) m).filter fun P' ↦ R P P').card := by
      let f : (Fin n × Fin d) × (Fin n × Fin d) → RegularPairing n d := fun p ↦
        if hg : GoodPair P p.1 p.2 then
          switchPairing P p.1 p.2
            (fun h ↦ hg.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _))
            (fun h ↦ hg.2.2.2.2.2 (h ▸ Finset.mem_insert_self _ _))
        else P
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro p hp
        have hg : GoodPair P p.1 p.2 := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_coe, Finset.mem_filter, f, hg, ↓reduceDIte]
        have hcnt := switchPairing_loop_counts P hg.1 hg.2.2.1 hg.2.2.2.1
          hg.2.2.2.2.1 hg.2.2.2.2.2
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ⟨p.1, p.2, hg, rfl⟩⟩
        · rw [hcnt.1, hPl]
        · rw [hcnt.2, hPm]
      · intro p₁ hp₁ p₂ hp₂ hfeq
        have hg₁ : GoodPair P p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hg₂ : GoodPair P p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        simp only [f, hg₁, hg₂, ↓reduceDIte] at hfeq
        have h12₁ : p₁.1 ≠ p₁.2 := fun h ↦ hg₁.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _)
        have h12₁' : p₁.1 ≠ P.1 p₁.2 := fun h ↦ hg₁.2.2.2.2.2 (h ▸ Finset.mem_insert_self _ _)
        have hchg₁ : (switchPairing P p₁.1 p₁.2 h12₁ h12₁').1 p₁.1 ≠ P.1 p₁.1 := by
          rw [switchPairing_apply]; simp only [↓reduceIte]
          intro h
          exact hg₁.2.2.2.2.1
            (by rw [congrArg Prod.fst h, hg₁.1]; exact Finset.mem_insert_self _ _)
        rw [hfeq] at hchg₁
        have hx₁_eq : p₁.1 = p₂.1 := by
          by_contra hne1
          have hne2 : p₁.1 ≠ p₂.2 := fun h ↦ by
            have := hg₂.2.2.1; rw [← h] at this; exact this hg₁.1
          have hne4 : p₁.1 ≠ P.1 p₂.2 := fun h ↦ by
            have h2 : (P.1 (P.1 p₂.2)).1 = (P.1 p₂.2).1 := by rw [← h]; exact hg₁.1
            rw [P.2.1] at h2
            exact hg₂.2.2.1 h2.symm
          have hne3 : p₁.1 ≠ P.1 p₂.1 := fun h ↦ by
            have hlt1 := hg₁.2.1
            have hlt2 := hg₂.2.1
            rw [h, P.2.1] at hlt1
            exact lt_asymm hlt1 hlt2
          rw [switchPairing_apply] at hchg₁
          simp [hne1, hne2, hne3, hne4] at hchg₁
        have hx₂_eq : p₁.2 = p₂.2 := by
          have heval := congrArg (fun Q : RegularPairing n d ↦ Q.1 p₁.1) hfeq
          rw [switchPairing_apply, switchPairing_apply] at heval
          simpa [hx₁_eq] using heval
        exact Prod.ext hx₁_eq hx₂_eq
    have hgood_ge : ℓ * (n * d / 2) ≤ GoodSet.card := by
      let Loops := Finset.univ.filter fun x₁ : Fin n × Fin d ↦
        (P.1 x₁).1 = x₁.1 ∧ x₁.2 < (P.1 x₁).2
      have hLoops : Loops.card = ℓ := by rw [← loopCount_eq]; exact hPl
      have hcard_eq : GoodSet.card = ∑ x₁ ∈ Loops,
          (Finset.univ.filter fun x₂ : Fin n × Fin d ↦
            (P.1 x₂).1 ≠ x₂.1 ∧ edgeMult P x₂.1 (P.1 x₂).1 = 1 ∧
            x₂.1 ∉ pairingClosedNbr P x₁.1 ∧ (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        rw [← Finset.sum_subset (Finset.subset_univ Loops)]
        · refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
          have hl := (Finset.mem_filter.mp hx₁).2
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun x₂ _ ↦ by simp [GoodPair, hl.1, hl.2]
        · intro x₁ _ hx₁
          have hnot : ¬ ((P.1 x₁).1 = x₁.1 ∧ x₁.2 < (P.1 x₁).2) :=
            fun h ↦ hx₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Finset.sum_eq_zero fun x₂ _ ↦ by
            have : ¬ GoodPair P x₁ x₂ := fun hg ↦ hnot ⟨hg.1, hg.2.1⟩
            simp [this]
      rw [hcard_eq]
      calc ℓ * (n * d / 2) = ∑ _x₁ ∈ Loops, (n * d / 2) := by
              rw [Finset.sum_const, smul_eq_mul, hLoops]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun x₁ _ ↦ ?_
            let BadL := Finset.univ.filter fun x₂ : Fin n × Fin d ↦ (P.1 x₂).1 = x₂.1
            let BadP := Finset.univ.filter fun x₂ : Fin n × Fin d ↦
              (P.1 x₂).1 ≠ x₂.1 ∧ 2 ≤ edgeMult P x₂.1 (P.1 x₂).1
            let BadN := Finset.univ.filter fun x₂ : Fin n × Fin d ↦
              x₂.1 ∈ pairingClosedNbr P x₁.1 ∨ (P.1 x₂).1 ∈ pairingClosedNbr P x₁.1
            let Good2 := Finset.univ.filter fun x₂ : Fin n × Fin d ↦
              (P.1 x₂).1 ≠ x₂.1 ∧ edgeMult P x₂.1 (P.1 x₂).1 = 1 ∧
              x₂.1 ∉ pairingClosedNbr P x₁.1 ∧ (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1
            have hcover :
                (Finset.univ : Finset (Fin n × Fin d)) ⊆ Good2 ∪ (BadL ∪ BadP ∪ BadN) := by
              intro x₂ _
              by_cases h1 : (P.1 x₂).1 = x₂.1
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))
              · by_cases h2 : 2 ≤ edgeMult P x₂.1 (P.1 x₂).1
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)))
                · have hm1 : edgeMult P x₂.1 (P.1 x₂).1 = 1 := by
                    have hpos : 0 < edgeMult P x₂.1 (P.1 x₂).1 := by
                      rw [edgeMult_eq]
                      exact Finset.card_pos.mpr
                        ⟨x₂.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
                    omega
                  by_cases h3 :
                      x₂.1 ∈ pairingClosedNbr P x₁.1 ∨ (P.1 x₂).1 ∈ pairingClosedNbr P x₁.1
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
                  · push Not at h3
                    exact Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hm1, h3.1, h3.2⟩)
            have htot : n * d ≤ Good2.card + BadL.card + BadP.card + BadN.card := by
              have h1 := Finset.card_le_card hcover
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
              have h2 := Finset.card_union_le Good2 (BadL ∪ BadP ∪ BadN)
              have h3 := Finset.card_union_le (BadL ∪ BadP) BadN
              have h4 := Finset.card_union_le BadL BadP
              omega
            have hBL : BadL.card = 2 * ℓ := by
              rw [← loopHalfEdges_eq, loopHalfEdges_eq_two_mul_loopCount, hPl]
            have hBP : BadP.card ≤ 4 * m := by
              rw [← hPm]; exact card_parallel_halfEdges_le P
            have hBN : BadN.card ≤ 2 * (d + 1) * d :=
              (card_incident_halfEdges_le P _).trans
                (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 (card_pairingClosedNbr_le P x₁.1)))
            have h4d2 : 2 * (d + 1) * d ≤ n * d / 4 := by
              have h1 : 2 * (d + 1) ≤ 4 * d := by omega
              have h2 : 2 * (d + 1) * d ≤ 4 * d * d := Nat.mul_le_mul_right d h1
              have h3 : 4 * (4 * d * d) ≤ n * d := by nlinarith
              omega
            have hbad_sum : BadL.card + BadP.card + BadN.card ≤ n * d / 4 + n * d / 4 := by omega
            set N := n * d
            change N / 2 ≤ Good2.card
            omega
    exact hgood_ge.trans hinj
  have hback : ∀ P' ∈ pairingLevel n d (ℓ - 1) m,
      ((pairingLevel n d ℓ m).filter fun P ↦ R P P').card ≤ n * d * (d - 1) / 2 := by
    intro P' _
    let Pairs := Finset.univ.filter fun t : Fin n × Fin d × Fin d ↦ t.2.1 < t.2.2
    have hcard_pairs : Pairs.card = n * (d * (d - 1) / 2) := by
      have h1 : Pairs.card = ∑ _u : Fin n,
          (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.card_filter]
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      congr 1
      have h2 : 2 * (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2).card = d * (d - 1) := by
        have hlt_eq :
            (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2).card =
            (Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1).card :=
          Finset.card_bij (fun p _ ↦ (p.2, p.1))
            (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
            (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        have hdisj : Disjoint (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2)
            (Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion :
            (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2) ∪
            (Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1) =
            Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2 := by
          ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_iff_lt_or_gt.symm
        have hne_card :
            (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2).card = d * (d - 1) := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          dsimp only
          have hrow : ∀ a : Fin d, (∑ b : Fin d, if a ≠ b then 1 else 0) = d - 1 := by
            intro a
            rw [← Finset.card_filter]
            have : (Finset.univ.filter fun b : Fin d ↦ a ≠ b) = Finset.univ.erase a := by
              ext b; simp [ne_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, Fintype.card_fin]
          simp_rw [hrow]
          simp
        have hu := Finset.card_union_of_disjoint hdisj
        rw [hunion, hne_card, ← hlt_eq, ← two_mul] at hu
        exact hu.symm
      omega
    have hsurj : ((pairingLevel n d ℓ m).filter fun P ↦ R P P').card ≤ Pairs.card := by
      let g : Fin n × Fin d × Fin d → RegularPairing n d := fun t ↦
        if h : (t.1, t.2.1) ≠ (t.1, t.2.2) ∧ (t.1, t.2.1) ≠ P'.1 (t.1, t.2.2) then
          switchPairing P' (t.1, t.2.1) (t.1, t.2.2) h.1 h.2
        else P'
      refine Finset.card_le_card_of_surjOn g fun P hP ↦ ?_
      obtain ⟨x₁, x₂, hg, hP'eq⟩ := (Finset.mem_filter.mp hP).2
      refine ⟨(x₁.1, x₁.2, (P.1 x₁).2),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2.1⟩), ?_⟩
      have h1 : (x₁.1, x₁.2) = x₁ := rfl
      have h2 : (x₁.1, (P.1 x₁).2) = P.1 x₁ := Prod.ext hg.1.symm rfl
      have hne1 : (x₁.1, x₁.2) ≠ (x₁.1, (P.1 x₁).2) := by
        rw [h1, h2]; exact (P.2.2 x₁).symm
      have hne2 : (x₁.1, x₁.2) ≠ P'.1 (x₁.1, (P.1 x₁).2) := by
        rw [h1, h2, hP'eq, switchPairing_apply]
        have h12 : x₁ ≠ x₂ := fun h ↦ hg.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _)
        have h12' : x₁ ≠ P.1 x₂ := fun h ↦ hg.2.2.2.2.2 (h ▸ Finset.mem_insert_self _ _)
        have hy1x1 : P.1 x₁ ≠ x₁ := P.2.2 x₁
        have hy1x2 : P.1 x₁ ≠ x₂ := fun h ↦ h12' (by rw [← h, P.2.1])
        simp [hy1x1, hy1x2, h12']
      have hboth : (x₁.1, x₁.2) ≠ (x₁.1, (P.1 x₁).2) ∧
          (x₁.1, x₁.2) ≠ P'.1 (x₁.1, (P.1 x₁).2) := ⟨hne1, hne2⟩
      dsimp only [g]
      split_ifs
      apply Subtype.ext; refine Equiv.ext fun z ↦ ?_
      rw [switchPairing_apply, h1, h2]
      have h12 : x₁ ≠ x₂ := fun h ↦ hg.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _)
      have h12' : x₁ ≠ P.1 x₂ := fun h ↦ hg.2.2.2.2.2 (h ▸ Finset.mem_insert_self _ _)
      have hy1x1 : P.1 x₁ ≠ x₁ := P.2.2 x₁
      have hy1x2 : P.1 x₁ ≠ x₂ := fun h ↦ h12' (by rw [← h, P.2.1])
      have hy2x2 : P.1 x₂ ≠ x₂ := P.2.2 x₂
      have hy1y2 : P.1 x₁ ≠ P.1 x₂ := fun h ↦ h12 (P.1.injective h)
      have hP'x1 : P'.1 x₁ = x₂ := by rw [hP'eq, switchPairing_apply]; simp
      have hP'y1 : P'.1 (P.1 x₁) = P.1 x₂ := by
        rw [hP'eq, switchPairing_apply]; simp [hy1x1, hy1x2]
      rw [hP'x1, hP'y1]
      by_cases hz1 : z = x₁
      · subst hz1; simp
      · by_cases hz2 : z = P.1 x₁
        · subst hz2; simp [hy1x1, P.2.1]
        · by_cases hz3 : z = x₂
          · subst hz3; simp [h12.symm, hy1x2.symm]
          · by_cases hz4 : z = P.1 x₂
            · subst hz4; simp [h12'.symm, hy1y2.symm, hy2x2, P.2.1]
            · simp only [hz1, hz2, hz3, hz4, ↓reduceIte]
              rw [hP'eq, switchPairing_apply]
              simp [hz1, hz3, hz2, hz4]
    have hdiv : n * (d * (d - 1) / 2) ≤ n * d * (d - 1) / 2 := by
      have heven : 2 ∣ d * (d - 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩
          simp only [Nat.add_sub_cancel]; ring
      obtain ⟨q, hq⟩ := heven
      have hassoc : n * d * (d - 1) = n * (d * (d - 1)) := by ring
      rw [hassoc, hq, Nat.mul_div_cancel_left _ (by omega),
        show n * (2 * q) = 2 * (n * q) by ring, Nat.mul_div_cancel_left _ (by omega)]
    exact hsurj.trans (hcard_pairs ▸ hdiv)
  have hdc := card_le_of_bipartite_degrees (pairingLevel n d ℓ m) (pairingLevel n d (ℓ - 1) m) R
    (ℓ * (n * d / 2)) (n * d * (d - 1) / 2) hforw hback
  have hcancel : n * d * (d - 1) / 2 ≤ d * (n * d / 2) := by
    have hk : d ≤ n * d / 2 := by
      have : 2 * d ≤ n * d := by nlinarith
      omega
    have h1 : n * d ≤ 2 * (n * d / 2) + 1 := by omega
    have h2 : n * d * (d - 1) ≤ (2 * (n * d / 2) + 1) * (d - 1) := Nat.mul_le_mul_right _ h1
    have h3 : (2 * (n * d / 2) + 1) * (d - 1) ≤ 2 * (d * (n * d / 2)) := by
      cases d with
      | zero => omega
      | succ d' =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    omega
  have hpos_half : 0 < n * d / 2 := by
    have : 2 ≤ n * d := by nlinarith
    omega
  have hstep : ℓ * (pairingLevel n d ℓ m).card * (n * d / 2) ≤
      d * (pairingLevel n d (ℓ - 1) m).card * (n * d / 2) := by
    calc ℓ * (pairingLevel n d ℓ m).card * (n * d / 2)
        = ℓ * (n * d / 2) * (pairingLevel n d ℓ m).card := by ring
      _ ≤ n * d * (d - 1) / 2 * (pairingLevel n d (ℓ - 1) m).card := hdc
      _ ≤ d * (n * d / 2) * (pairingLevel n d (ℓ - 1) m).card := Nat.mul_le_mul_right _ hcancel
      _ = d * (pairingLevel n d (ℓ - 1) m).card * (n * d / 2) := by ring
  exact Nat.le_of_mul_le_mul_right hstep hpos_half

/-- Effect of `switchPairing` on `loopCount` and `excessMult` when switching a parallel edge
`{x₁, y₁}` of a loopless pairing `P` with a clean edge `{x₂, y₂}` outside
`pairingClosedNbr P x₁.1 ∪ pairingClosedNbr P (P.1 x₁).1`. -/
private theorem switchPairing_par_counts {n d : ℕ} (P : RegularPairing n d)
    (hnl : loopCount P = 0) {x₁ x₂ : Fin n × Fin d}
    (hpar : 2 ≤ edgeMult P x₁.1 (P.1 x₁).1)
    (hclean_mult : edgeMult P x₂.1 (P.1 x₂).1 = 1)
    (hx₂_far₁ : x₂.1 ∉ pairingClosedNbr P x₁.1)
    (hx₂_far₂ : x₂.1 ∉ pairingClosedNbr P (P.1 x₁).1)
    (hy₂_far₁ : (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1)
    (hy₂_far₂ : (P.1 x₂).1 ∉ pairingClosedNbr P (P.1 x₁).1) :
    let h12 : x₁ ≠ x₂ := fun h ↦ hx₂_far₁ (h ▸ Finset.mem_insert_self _ _)
    let h12' : x₁ ≠ P.1 x₂ := fun h ↦ hy₂_far₁ (h ▸ Finset.mem_insert_self _ _)
    let P' := switchPairing P x₁ x₂ h12 h12'
    loopCount P' = 0 ∧ excessMult P' = excessMult P - 1 := by
  intro h12 h12' P'
  have hno_loop : ∀ z : Fin n × Fin d, (P.1 z).1 ≠ z.1 := by
    intro z h
    have hlh0 : loopHalfEdges P = 0 := by rw [loopHalfEdges_eq_two_mul_loopCount, hnl]
    have hpos : 0 < loopHalfEdges P := by
      rw [loopHalfEdges_eq]
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    omega
  set u := x₁.1
  set v := (P.1 x₁).1
  set a := x₂.1
  set b := (P.1 x₂).1
  have huv : u ≠ v := (hno_loop x₁).symm
  have hab : a ≠ b := (hno_loop x₂).symm
  have hua : u ≠ a := fun h ↦ hx₂_far₁ (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hub : u ≠ b := fun h ↦ hy₂_far₁ (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hva : v ≠ a := fun h ↦ hx₂_far₂ (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hvb : v ≠ b := fun h ↦ hy₂_far₂ (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hmult_ua0 : edgeMult P u a = 0 := by
    by_contra h0; exact hx₂_far₁ (mem_pairingClosedNbr_of_edgeMult_pos P (Nat.pos_of_ne_zero h0))
  have hmult_vb0 : edgeMult P v b = 0 := by
    by_contra h0; exact hy₂_far₂ (mem_pairingClosedNbr_of_edgeMult_pos P (Nat.pos_of_ne_zero h0))
  have hloop' : loopCount P' = 0 := by
    rw [loopCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    have h1 := hz.1
    simp only [P', switchPairing_apply] at h1
    by_cases hz1 : z = x₁
    · subst hz1; simp only [↓reduceIte] at h1; exact hua.symm h1
    · by_cases hz2 : z = x₂
      · subst hz2; simp only [hz1, ↓reduceIte] at h1; exact hua h1
      · by_cases hz3 : z = P.1 x₁
        · subst hz3; simp only [hz1, hz2, ↓reduceIte] at h1; exact hvb.symm h1
        · by_cases hz4 : z = P.1 x₂
          · subst hz4; simp only [hz1, hz2, hz3, ↓reduceIte] at h1; exact hvb h1
          · simp only [hz1, hz2, hz3, hz4, ↓reduceIte] at h1; exact hno_loop z h1
  have hmult_uv : edgeMult P' u v = edgeMult P u v - 1 := by
    rw [edgeMult_eq, edgeMult_eq]
    let S := Finset.univ.filter fun c : Fin d ↦ (P.1 (u, c)).1 = v
    let S' := Finset.univ.filter fun c : Fin d ↦ (P'.1 (u, c)).1 = v
    have hx₁S : x₁.2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hS' : S' = S.erase x₁.2 := by
      ext c
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, P',
        switchPairing_apply]
      by_cases hc : c = x₁.2
      · subst hc
        have hpair : (u, x₁.2) = x₁ := rfl
        simp only [hpair, ↓reduceIte]
        exact ⟨fun h ↦ absurd h hva.symm, fun h ↦ absurd rfl h.1⟩
      · have hne1 : (u, c) ≠ x₁ := fun h ↦ hc (show (u, c).2 = x₁.2 from congrArg Prod.snd h)
        have hne2 : (u, c) ≠ x₂ := fun h ↦ hua (show (u, c).1 = x₂.1 from congrArg Prod.fst h)
        have hne3 : (u, c) ≠ P.1 x₁ :=
          fun h ↦ huv (show (u, c).1 = (P.1 x₁).1 from congrArg Prod.fst h)
        have hne4 : (u, c) ≠ P.1 x₂ :=
          fun h ↦ hub (show (u, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)
        simp only [hne1, hne2, hne3, hne4, ↓reduceIte]
        exact ⟨fun h ↦ ⟨hc, h⟩, fun ⟨_, h⟩ ↦ h⟩
    change S'.card = S.card - 1
    rw [hS', Finset.card_erase_of_mem hx₁S]
  have hmult_other : ∀ p q : Fin n, p < q → ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) →
      edgeMult P' p q - 1 = edgeMult P p q - 1 := by
    intro p q hpq hnotuv
    by_cases h1 : (p = u ∧ q = a) ∨ (p = a ∧ q = u)
    · have hP0 : edgeMult P p q = 0 := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmult_ua0
        · rw [edgeMult_comm]; exact hmult_ua0
      have hP'1 : edgeMult P' p q ≤ 1 := by
        suffices edgeMult P' u a ≤ 1 by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact this
          · rw [edgeMult_comm]; exact this
        rw [edgeMult_eq, Finset.card_le_one]
        intro c₁ hc₁ c₂ hc₂
        have hq : ∀ c : Fin d, (P'.1 (u, c)).1 = a → c = x₁.2 := by
          intro c hc
          simp only [P', switchPairing_apply] at hc
          by_cases hcz1 : (u, c) = x₁
          · exact show (u, c).2 = x₁.2 from congrArg Prod.snd hcz1
          · have hcz2 : (u, c) ≠ x₂ := fun h ↦ hua (show (u, c).1 = x₂.1 from congrArg Prod.fst h)
            have hcz3 : (u, c) ≠ P.1 x₁ :=
              fun h ↦ huv (show (u, c).1 = (P.1 x₁).1 from congrArg Prod.fst h)
            have hcz4 : (u, c) ≠ P.1 x₂ :=
              fun h ↦ hub (show (u, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)
            simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte] at hc
            have hpos : 0 < edgeMult P u a := by
              rw [edgeMult_eq]
              exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
            omega
        exact (hq c₁ (Finset.mem_filter.mp hc₁).2).trans
          (hq c₂ (Finset.mem_filter.mp hc₂).2).symm
      omega
    · by_cases h2 : (p = v ∧ q = b) ∨ (p = b ∧ q = v)
      · have hP0 : edgeMult P p q = 0 := by
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hmult_vb0
          · rw [edgeMult_comm]; exact hmult_vb0
        have hP'1 : edgeMult P' p q ≤ 1 := by
          suffices edgeMult P' v b ≤ 1 by
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this
            · rw [edgeMult_comm]; exact this
          rw [edgeMult_eq, Finset.card_le_one]
          intro c₁ hc₁ c₂ hc₂
          have hq : ∀ c : Fin d, (P'.1 (v, c)).1 = b → c = (P.1 x₁).2 := by
            intro c hc
            simp only [P', switchPairing_apply] at hc
            have hcz1 : (v, c) ≠ x₁ :=
              fun h ↦ huv.symm (show (v, c).1 = x₁.1 from congrArg Prod.fst h)
            have hcz2 : (v, c) ≠ x₂ := fun h ↦ hva (show (v, c).1 = x₂.1 from congrArg Prod.fst h)
            have hcz4 : (v, c) ≠ P.1 x₂ :=
              fun h ↦ hvb (show (v, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)
            by_cases hcz3 : (v, c) = P.1 x₁
            · exact show (v, c).2 = (P.1 x₁).2 from congrArg Prod.snd hcz3
            · simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte] at hc
              have hpos : 0 < edgeMult P v b := by
                rw [edgeMult_eq]
                exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
              omega
          exact (hq c₁ (Finset.mem_filter.mp hc₁).2).trans
            (hq c₂ (Finset.mem_filter.mp hc₂).2).symm
        omega
      · by_cases h3 : (p = a ∧ q = b) ∨ (p = b ∧ q = a)
        · have hP1 : edgeMult P p q = 1 := by
            rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclean_mult
            · rw [edgeMult_comm]; exact hclean_mult
          have hP'0 : edgeMult P' p q = 0 := by
            suffices edgeMult P' a b = 0 by
              rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact this
              · rw [edgeMult_comm]; exact this
            rw [edgeMult_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _ hc
            simp only [P', switchPairing_apply] at hc
            have hcz1 : (a, c) ≠ x₁ :=
              fun h ↦ hua.symm (show (a, c).1 = x₁.1 from congrArg Prod.fst h)
            have hcz3 : (a, c) ≠ P.1 x₁ :=
              fun h ↦ hva.symm (show (a, c).1 = (P.1 x₁).1 from congrArg Prod.fst h)
            have hcz4 : (a, c) ≠ P.1 x₂ :=
              fun h ↦ hab (show (a, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)
            by_cases hcz2 : (a, c) = x₂
            · simp only [hcz1, ↓reduceIte] at hc
              simp only [hcz2, ↓reduceIte] at hc
              exact hub hc
            · simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte] at hc
              have hne : c ≠ x₂.2 := fun h ↦ hcz2 (Prod.ext rfl h)
              let T := Finset.univ.filter fun c' : Fin d ↦ (P.1 (a, c')).1 = b
              have hle1 : T.card ≤ 1 := by
                have hT : T.card = edgeMult P a b := (edgeMult_eq P a b).symm
                omega
              have hcT : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
              have hxT : x₂.2 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              exact hne (Finset.card_le_one.mp hle1 c hcT x₂.2 hxT)
          omega
        · suffices edgeMult P' p q = edgeMult P p q by rw [this]
          rw [edgeMult_eq, edgeMult_eq]
          congr 1; ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P', switchPairing_apply]
          by_cases hcz1 : (p, c) = x₁
          · have hpu : p = u := show (p, c).1 = x₁.1 from congrArg Prod.fst hcz1
            have hqa : q ≠ a := fun h ↦ h1 (Or.inl ⟨hpu, h⟩)
            have hqv : q ≠ v := fun h ↦ hnotuv (Or.inl ⟨hpu, h⟩)
            simp only [hcz1, ↓reduceIte]
            exact ⟨fun h ↦ absurd h.symm hqa, fun h ↦ absurd h.symm hqv⟩
          · by_cases hcz2 : (p, c) = x₂
            · have hpa : p = a := show (p, c).1 = x₂.1 from congrArg Prod.fst hcz2
              have hqu : q ≠ u := fun h ↦ h1 (Or.inr ⟨hpa, h⟩)
              have hqb : q ≠ b := fun h ↦ h3 (Or.inl ⟨hpa, h⟩)
              simp only [hcz1, ↓reduceIte]
              simp only [hcz2, ↓reduceIte]
              exact ⟨fun h ↦ absurd h.symm hqu, fun h ↦ absurd h.symm hqb⟩
            · by_cases hcz3 : (p, c) = P.1 x₁
              · have hpv : p = v := show (p, c).1 = (P.1 x₁).1 from congrArg Prod.fst hcz3
                have hqb : q ≠ b := fun h ↦ h2 (Or.inl ⟨hpv, h⟩)
                have hqu : q ≠ u := fun h ↦ hnotuv (Or.inr ⟨hpv, h⟩)
                simp only [hcz1, hcz2, ↓reduceIte]
                simp only [hcz3, ↓reduceIte]
                exact ⟨fun h ↦ absurd h.symm hqb,
                  fun h ↦ by rw [P.2.1] at h; exact absurd h.symm hqu⟩
              · by_cases hcz4 : (p, c) = P.1 x₂
                · have hpb : p = b := show (p, c).1 = (P.1 x₂).1 from congrArg Prod.fst hcz4
                  have hqv : q ≠ v := fun h ↦ h2 (Or.inr ⟨hpb, h⟩)
                  have hqa : q ≠ a := fun h ↦ h3 (Or.inr ⟨hpb, h⟩)
                  simp only [hcz1, hcz2, hcz3, ↓reduceIte]
                  simp only [hcz4, ↓reduceIte]
                  exact ⟨fun h ↦ absurd h.symm hqv,
                    fun h ↦ by rw [P.2.1] at h; exact absurd h.symm hqa⟩
                · simp only [hcz1, hcz2, hcz3, hcz4, ↓reduceIte]
  refine ⟨hloop', ?_⟩
  let p₀ := min u v
  let q₀ := max u v
  have hp₀q₀ : p₀ < q₀ := by
    rcases lt_or_gt_of_ne huv with h | h
    · simp [p₀, q₀, h]
    · simp [p₀, q₀, h.le, h]
  have hp₀q₀_uv : (p₀ = u ∧ q₀ = v) ∨ (p₀ = v ∧ q₀ = u) := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact Or.inl ⟨min_eq_left h.le, max_eq_right h.le⟩
    · exact Or.inr ⟨min_eq_right h.le, max_eq_left h.le⟩
  have hmult_pq : edgeMult P' p₀ q₀ = edgeMult P p₀ q₀ - 1 ∧ 2 ≤ edgeMult P p₀ q₀ := by
    rcases hp₀q₀_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨hmult_uv, hpar⟩
    · rw [h1, h2, edgeMult_comm P', edgeMult_comm P]; exact ⟨hmult_uv, hpar⟩
  have hsum_add : excessMult P' + 1 = excessMult P := by
    rw [excessMult_eq, excessMult_eq]
    have hsplit : ∀ f : Fin n → Fin n → ℕ,
        (∑ p : Fin n, ∑ q : Fin n, f p q) =
          f p₀ q₀ + ∑ p : Fin n, ∑ q : Fin n, if p = p₀ ∧ q = q₀ then 0 else f p q := by
      intro f
      have h1 : ∀ p : Fin n,
          (∑ q : Fin n, f p q) =
            (if p = p₀ then f p₀ q₀ else 0) +
              ∑ q : Fin n, if p = p₀ ∧ q = q₀ then 0 else f p q := by
        intro p
        by_cases hp : p = p₀
        · subst hp
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
          congr 1
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q₀)]
          simp only [and_self, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
          simp [hne]
        · simp only [hp, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun q _ ↦ by simp only [false_and, ↓reduceIte]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single p₀]
      · simp
      · intro p _ hp; simp [hp]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hsplit (fun p q ↦ if p < q then edgeMult P' p q - 1 else 0),
      hsplit (fun p q ↦ if p < q then edgeMult P p q - 1 else 0)]
    have hrest :
        (∑ p : Fin n, ∑ q : Fin n,
          if p = p₀ ∧ q = q₀ then 0 else if p < q then edgeMult P' p q - 1 else 0) =
        ∑ p : Fin n, ∑ q : Fin n,
          if p = p₀ ∧ q = q₀ then 0 else if p < q then edgeMult P p q - 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases heq : p = p₀ ∧ q = q₀
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        by_cases hlt : p < q
        · simp only [hlt, ↓reduceIte]
          have hnot : ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact heq ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
            · exact heq ⟨(min_eq_right hlt.le).symm, (max_eq_left hlt.le).symm⟩
          exact hmult_other p q hlt hnot
        · simp [hlt]
    rw [hrest]
    simp only [hp₀q₀, ↓reduceIte]
    omega
  omega

/-- Parallel-edge switching inequality: for `2 * m ≤ n * d / 8`, `48 * d ≤ n`, `1 ≤ d`,
`m * |P(0, m)| ≤ d^2 * |P(0, m - 1)|`. -/
theorem card_pairingLevel_par_le {n d m : ℕ} (hd : 1 ≤ d) (hn : 48 * d ≤ n)
    (hbound : 2 * m ≤ n * d / 8) :
    m * (pairingLevel n d 0 m).card ≤ d ^ 2 * (pairingLevel n d 0 (m - 1)).card := by
  classical
  let GoodPair (P : RegularPairing n d) (x₁ x₂ : Fin n × Fin d) : Prop :=
    2 ≤ edgeMult P x₁.1 (P.1 x₁).1 ∧ x₁.1 < (P.1 x₁).1 ∧
    edgeMult P x₂.1 (P.1 x₂).1 = 1 ∧
    x₂.1 ∉ pairingClosedNbr P x₁.1 ∧ x₂.1 ∉ pairingClosedNbr P (P.1 x₁).1 ∧
    (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1 ∧ (P.1 x₂).1 ∉ pairingClosedNbr P (P.1 x₁).1
  let R (P P' : RegularPairing n d) : Prop :=
    ∃ (x₁ x₂ : Fin n × Fin d) (hg : GoodPair P x₁ x₂),
      P' = switchPairing P x₁ x₂
        (fun h ↦ hg.2.2.2.1 (h ▸ Finset.mem_insert_self _ _))
        (fun h ↦ hg.2.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _))
  have hforw : ∀ P ∈ pairingLevel n d 0 m,
      m * (n * d / 2) ≤ ((pairingLevel n d 0 (m - 1)).filter fun P' ↦ R P P').card := by
    intro P hP
    obtain ⟨hPl, hPm⟩ := (Finset.mem_filter.mp hP).2
    have hno_loop : ∀ z : Fin n × Fin d, (P.1 z).1 ≠ z.1 := by
      intro z h
      have hlh0 : loopHalfEdges P = 0 := by rw [loopHalfEdges_eq_two_mul_loopCount, hPl]
      have hpos : 0 < loopHalfEdges P := by
        rw [loopHalfEdges_eq]
        exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    let GoodSet := Finset.univ.filter fun p : (Fin n × Fin d) × (Fin n × Fin d) ↦
      GoodPair P p.1 p.2
    have hinj :
        GoodSet.card ≤ ((pairingLevel n d 0 (m - 1)).filter fun P' ↦ R P P').card := by
      let f : (Fin n × Fin d) × (Fin n × Fin d) → RegularPairing n d := fun p ↦
        if hg : GoodPair P p.1 p.2 then
          switchPairing P p.1 p.2
            (fun h ↦ hg.2.2.2.1 (h ▸ Finset.mem_insert_self _ _))
            (fun h ↦ hg.2.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _))
        else P
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro p hp
        have hg : GoodPair P p.1 p.2 := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_coe, Finset.mem_filter, f, hg, ↓reduceDIte]
        have hcnt := switchPairing_par_counts P hPl hg.1 hg.2.2.1 hg.2.2.2.1
          hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt.1, ?_⟩, ⟨p.1, p.2, hg, rfl⟩⟩
        rw [hcnt.2, hPm]
      · intro p₁ hp₁ p₂ hp₂ hfeq
        have hg₁ : GoodPair P p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hg₂ : GoodPair P p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        simp only [f, hg₁, hg₂, ↓reduceDIte] at hfeq
        have h12₁ : p₁.1 ≠ p₁.2 := fun h ↦ hg₁.2.2.2.1 (h ▸ Finset.mem_insert_self _ _)
        have h12₁' : p₁.1 ≠ P.1 p₁.2 := fun h ↦ hg₁.2.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _)
        have hchg₁ : (switchPairing P p₁.1 p₁.2 h12₁ h12₁').1 p₁.1 ≠ P.1 p₁.1 := by
          rw [switchPairing_apply]; simp only [↓reduceIte]
          intro h
          exact hg₁.2.2.2.2.1
            (by rw [congrArg Prod.fst h]; exact Finset.mem_insert_self _ _)
        rw [hfeq] at hchg₁
        have hx₁_eq : p₁.1 = p₂.1 := by
          by_contra hne1
          have hne2 : p₁.1 ≠ p₂.2 := fun h ↦ by
            have := hg₂.2.2.1; rw [← h] at this; have := hg₁.1; omega
          have hne4 : p₁.1 ≠ P.1 p₂.2 := fun h ↦ by
            have h1 := hg₂.2.2.1
            have hp2 : P.1 p₁.1 = p₂.2 := by rw [h, P.2.1]
            rw [edgeMult_comm, ← h, ← hp2] at h1
            have := hg₁.1; omega
          have hne3 : p₁.1 ≠ P.1 p₂.1 := fun h ↦ by
            have h1 := hg₁.2.1
            have h2 := hg₂.2.1
            rw [h, P.2.1] at h1
            exact lt_asymm h1 h2
          rw [switchPairing_apply] at hchg₁
          simp [hne1, hne2, hne3, hne4] at hchg₁
        have hx₂_eq : p₁.2 = p₂.2 := by
          have heval := congrArg (fun Q : RegularPairing n d ↦ Q.1 p₁.1) hfeq
          rw [switchPairing_apply, switchPairing_apply] at heval
          simpa [hx₁_eq] using heval
        exact Prod.ext hx₁_eq hx₂_eq
    have hgood_ge : m * (n * d / 2) ≤ GoodSet.card := by
      let Par := Finset.univ.filter fun x₁ : Fin n × Fin d ↦
        2 ≤ edgeMult P x₁.1 (P.1 x₁).1 ∧ x₁.1 < (P.1 x₁).1
      have hPar_ge : m ≤ Par.card := by
        rw [← hPm, excessMult_eq]
        have hPar_eq : Par.card =
            ∑ u : Fin n, ∑ v : Fin n,
              if u < v ∧ 2 ≤ edgeMult P u v then edgeMult P u v else 0 := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hsplit :
              (∑ a : Fin d,
                if 2 ≤ edgeMult P u (P.1 (u, a)).1 ∧ u < (P.1 (u, a)).1 then 1 else 0) =
              ∑ v : Fin n, ∑ a : Fin d,
                if (P.1 (u, a)).1 = v ∧ u < v ∧ 2 ≤ edgeMult P u v then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_eq_single (P.1 (u, a)).1]
            · by_cases h1 : 2 ≤ edgeMult P u (P.1 (u, a)).1 ∧ u < (P.1 (u, a)).1
              · simp [h1.1, h1.2]
              · have hnot : ¬ (u < (P.1 (u, a)).1 ∧ 2 ≤ edgeMult P u (P.1 (u, a)).1) :=
                  fun h ↦ h1 ⟨h.2, h.1⟩
                simp [h1, hnot]
            · intro v _ hv; simp [Ne.symm hv]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [hsplit]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases h : u < v ∧ 2 ≤ edgeMult P u v
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
            have h2 := h.2
            rw [edgeMult_eq] at h2 ⊢; rw [Finset.card_filter]
            exact Finset.sum_congr rfl fun a _ ↦ by simp [h.1, h2]
          · simp [h]
        rw [hPar_eq]
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        by_cases hlt : u < v
        · by_cases hm2 : 2 ≤ edgeMult P u v
          · simp only [hlt, hm2, and_self, ↓reduceIte]; omega
          · simp only [hlt, hm2, and_false, ↓reduceIte]; omega
        · simp [hlt]
      have hcard_eq : GoodSet.card = ∑ x₁ ∈ Par,
          (Finset.univ.filter fun x₂ : Fin n × Fin d ↦
            edgeMult P x₂.1 (P.1 x₂).1 = 1 ∧
            x₂.1 ∉ pairingClosedNbr P x₁.1 ∧ x₂.1 ∉ pairingClosedNbr P (P.1 x₁).1 ∧
            (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1 ∧
              (P.1 x₂).1 ∉ pairingClosedNbr P (P.1 x₁).1).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        rw [← Finset.sum_subset (Finset.subset_univ Par)]
        · refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
          have hl := (Finset.mem_filter.mp hx₁).2
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun x₂ _ ↦ by simp [GoodPair, hl.1, hl.2]
        · intro x₁ _ hx₁
          have hnot : ¬ (2 ≤ edgeMult P x₁.1 (P.1 x₁).1 ∧ x₁.1 < (P.1 x₁).1) :=
            fun h ↦ hx₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Finset.sum_eq_zero fun x₂ _ ↦ by
            have : ¬ GoodPair P x₁ x₂ := fun hg ↦ hnot ⟨hg.1, hg.2.1⟩
            simp [this]
      rw [hcard_eq]
      calc m * (n * d / 2) ≤ Par.card * (n * d / 2) := Nat.mul_le_mul_right _ hPar_ge
        _ = ∑ _x₁ ∈ Par, (n * d / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun x₁ _ ↦ ?_
            let BadP := Finset.univ.filter fun x₂ : Fin n × Fin d ↦
              (P.1 x₂).1 ≠ x₂.1 ∧ 2 ≤ edgeMult P x₂.1 (P.1 x₂).1
            let S := pairingClosedNbr P x₁.1 ∪ pairingClosedNbr P (P.1 x₁).1
            let BadN := Finset.univ.filter fun x₂ : Fin n × Fin d ↦
              x₂.1 ∈ S ∨ (P.1 x₂).1 ∈ S
            let Good2 := Finset.univ.filter fun x₂ : Fin n × Fin d ↦
              edgeMult P x₂.1 (P.1 x₂).1 = 1 ∧
              x₂.1 ∉ pairingClosedNbr P x₁.1 ∧ x₂.1 ∉ pairingClosedNbr P (P.1 x₁).1 ∧
              (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1 ∧ (P.1 x₂).1 ∉ pairingClosedNbr P (P.1 x₁).1
            have hcover :
                (Finset.univ : Finset (Fin n × Fin d)) ⊆ Good2 ∪ (BadP ∪ BadN) := by
              intro x₂ _
              by_cases h2 : 2 ≤ edgeMult P x₂.1 (P.1 x₂).1
              · exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_loop x₂, h2⟩))
              · have hm1 : edgeMult P x₂.1 (P.1 x₂).1 = 1 := by
                  have hpos : 0 < edgeMult P x₂.1 (P.1 x₂).1 := by
                    rw [edgeMult_eq]
                    exact Finset.card_pos.mpr ⟨x₂.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
                  omega
                by_cases h3 : x₂.1 ∈ S ∨ (P.1 x₂).1 ∈ S
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
                · push Not at h3
                  have ha :
                      x₂.1 ∉ pairingClosedNbr P x₁.1 ∧ x₂.1 ∉ pairingClosedNbr P (P.1 x₁).1 := by
                    simpa [S, Finset.mem_union, not_or] using h3.1
                  have hb : (P.1 x₂).1 ∉ pairingClosedNbr P x₁.1 ∧
                      (P.1 x₂).1 ∉ pairingClosedNbr P (P.1 x₁).1 := by
                    simpa [S, Finset.mem_union, not_or] using h3.2
                  exact Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, ha.1, ha.2, hb.1, hb.2⟩)
            have htot : n * d ≤ Good2.card + BadP.card + BadN.card := by
              have h1 := Finset.card_le_card hcover
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
              have h2 := Finset.card_union_le Good2 (BadP ∪ BadN)
              have h3 := Finset.card_union_le BadP BadN
              omega
            have hBP : BadP.card ≤ 4 * m := by rw [← hPm]; exact card_parallel_halfEdges_le P
            have hS : S.card ≤ 2 * (d + 1) := by
              have h0 : S.card ≤ (pairingClosedNbr P x₁.1).card +
                  (pairingClosedNbr P (P.1 x₁).1).card := Finset.card_union_le _ _
              have h1 := card_pairingClosedNbr_le P x₁.1
              have h2 := card_pairingClosedNbr_le P (P.1 x₁).1
              omega
            have hBN : BadN.card ≤ 4 * (d + 1) * d :=
              (card_incident_halfEdges_le P S).trans (Nat.mul_le_mul_right d (by omega))
            have h8d2 : 4 * (d + 1) * d ≤ n * d / 4 := by
              have h1 : 4 * (d + 1) ≤ 8 * d := by omega
              have h2 : 4 * (d + 1) * d ≤ 8 * d * d := Nat.mul_le_mul_right d h1
              have h3 : 4 * (8 * d * d) ≤ n * d := by nlinarith
              omega
            have hbad_sum : BadP.card + BadN.card ≤ n * d / 4 + n * d / 4 := by omega
            set N := n * d
            change N / 2 ≤ Good2.card
            omega
    exact hgood_ge.trans hinj
  have hback : ∀ P' ∈ pairingLevel n d 0 (m - 1),
      ((pairingLevel n d 0 m).filter fun P ↦ R P P').card ≤ (n * d / 2) * d ^ 2 := by
    intro P' hP'
    have hP'l : loopCount P' = 0 := (Finset.mem_filter.mp hP').2.1
    have hno_loop' : ∀ z : Fin n × Fin d, (P'.1 z).1 ≠ z.1 := by
      intro z h
      have hlh0 : loopHalfEdges P' = 0 := by rw [loopHalfEdges_eq_two_mul_loopCount, hP'l]
      have hpos : 0 < loopHalfEdges P' := by
        rw [loopHalfEdges_eq]
        exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    let Edges' := Finset.univ.filter fun z : Fin n × Fin d ↦ z.1 < (P'.1 z).1
    have hEdges'_card : Edges'.card = n * d / 2 := by
      let Gt' := Finset.univ.filter fun z : Fin n × Fin d ↦ (P'.1 z).1 < z.1
      have hdisj : Disjoint Edges' Gt' := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Edges' ∪ Gt' = Finset.univ := by
        ext z
        simp only [Edges', Gt', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact lt_or_gt_of_ne (hno_loop' z).symm
      have hbij : Edges'.card = Gt'.card :=
        Finset.card_bij (fun z _ ↦ P'.1 z)
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [P'.2.1]; exact (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ _ _ h ↦ P'.1.injective h)
          (fun z hz ↦ ⟨P'.1 z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [P'.2.1]; exact (Finset.mem_filter.mp hz).2⟩, P'.2.1 z⟩)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        ← hbij, ← two_mul] at htot
      omega
    let Choices := Edges' ×ˢ (Finset.univ : Finset (Fin d × Fin d))
    have hChoices_card : Choices.card = (n * d / 2) * d ^ 2 := by
      rw [Finset.card_product, hEdges'_card, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, sq]
    have hsurj : ((pairingLevel n d 0 m).filter fun P ↦ R P P').card ≤ Choices.card := by
      let g : (Fin n × Fin d) × (Fin d × Fin d) → RegularPairing n d := fun t ↦
        let u := t.1.1
        let v := (P'.1 t.1).1
        if h : (u, t.2.1) ≠ (v, t.2.2) ∧ (u, t.2.1) ≠ P'.1 (v, t.2.2) then
          switchPairing P' (u, t.2.1) (v, t.2.2) h.1 h.2
        else P'
      refine Finset.card_le_card_of_surjOn g fun P hP ↦ ?_
      obtain ⟨hPl, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
      obtain ⟨x₁, x₂, hg, hP'eq⟩ := (Finset.mem_filter.mp hP).2
      have hmult_ge1 : 1 ≤ edgeMult P' x₁.1 (P.1 x₁).1 := by
        have hS : 2 ≤ (Finset.univ.filter fun c : Fin d ↦
            (P.1 (x₁.1, c)).1 = (P.1 x₁).1).card := by
          rw [← edgeMult_eq]; exact hg.1
        have hex : ∃ c : Fin d, c ≠ x₁.2 ∧ (P.1 (x₁.1, c)).1 = (P.1 x₁).1 := by
          by_contra hall
          push Not at hall
          have hsub :
              (Finset.univ.filter fun c : Fin d ↦ (P.1 (x₁.1, c)).1 = (P.1 x₁).1) ⊆ {x₁.2} := by
            intro c hc
            rw [Finset.mem_singleton]
            by_contra hne
            exact hall c hne (Finset.mem_filter.mp hc).2
          have := Finset.card_le_card hsub
          simp at this; omega
        obtain ⟨c, hcne, hcm⟩ := hex
        have hc_in : (P'.1 (x₁.1, c)).1 = (P.1 x₁).1 := by
          rw [hP'eq, switchPairing_apply]
          have h1 : (x₁.1, c) ≠ x₁ :=
            fun h ↦ hcne (show (x₁.1, c).2 = x₁.2 from congrArg Prod.snd h)
          have h2 : (x₁.1, c) ≠ x₂ := fun h ↦
            hg.2.2.2.1 (by
              rw [← (show (x₁.1, c).1 = x₂.1 from congrArg Prod.fst h)]
              exact Finset.mem_insert_self _ _)
          have h3 : (x₁.1, c) ≠ P.1 x₁ :=
            fun h ↦ (ne_of_lt hg.2.1) (show (x₁.1, c).1 = (P.1 x₁).1 from congrArg Prod.fst h)
          have h4 : (x₁.1, c) ≠ P.1 x₂ := fun h ↦
            hg.2.2.2.2.2.1 (by
              rw [← (show (x₁.1, c).1 = (P.1 x₂).1 from congrArg Prod.fst h)]
              exact Finset.mem_insert_self _ _)
          simp [h1, h2, h3, h4, hcm]
        rw [edgeMult_eq]
        exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_in⟩⟩
      rw [edgeMult_eq] at hmult_ge1
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hmult_ge1
      have hc₀_eq : (P'.1 (x₁.1, c₀)).1 = (P.1 x₁).1 := (Finset.mem_filter.mp hc₀).2
      let z₀ : Fin n × Fin d := (x₁.1, c₀)
      have hz₀_mem : z₀ ∈ Edges' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [z₀]; rw [hc₀_eq]; exact hg.2.1⟩
      refine ⟨(z₀, (x₁.2, (P.1 x₁).2)),
        Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hz₀_mem, Finset.mem_univ _⟩), ?_⟩
      have hv : (P'.1 z₀).1 = (P.1 x₁).1 := hc₀_eq
      have hx₁_eq : (z₀.1, x₁.2) = x₁ := rfl
      have hy₁_eq : ((P'.1 z₀).1, (P.1 x₁).2) = P.1 x₁ := Prod.ext hv rfl
      have h12 : x₁ ≠ x₂ := fun h ↦ hg.2.2.2.1 (h ▸ Finset.mem_insert_self _ _)
      have h12' : x₁ ≠ P.1 x₂ := fun h ↦ hg.2.2.2.2.2.1 (h ▸ Finset.mem_insert_self _ _)
      have hy1x1 : P.1 x₁ ≠ x₁ := P.2.2 x₁
      have hy1x2 : P.1 x₁ ≠ x₂ := fun h ↦ h12' (by rw [← h, P.2.1])
      have hy2x2 : P.1 x₂ ≠ x₂ := P.2.2 x₂
      have hy1y2 : P.1 x₁ ≠ P.1 x₂ := fun h ↦ h12 (P.1.injective h)
      have hP'x1 : P'.1 x₁ = x₂ := by rw [hP'eq, switchPairing_apply]; simp
      have hP'y1 : P'.1 (P.1 x₁) = P.1 x₂ := by
        rw [hP'eq, switchPairing_apply]; simp [hy1x1, hy1x2]
      have hne1 : (z₀.1, x₁.2) ≠ ((P'.1 z₀).1, (P.1 x₁).2) := by
        rw [hx₁_eq, hy₁_eq]; exact hy1x1.symm
      have hne2 : (z₀.1, x₁.2) ≠ P'.1 ((P'.1 z₀).1, (P.1 x₁).2) := by
        rw [hx₁_eq, hy₁_eq, hP'y1]; exact h12'
      have hboth : (z₀.1, x₁.2) ≠ ((P'.1 z₀).1, (P.1 x₁).2) ∧
          (z₀.1, x₁.2) ≠ P'.1 ((P'.1 z₀).1, (P.1 x₁).2) := ⟨hne1, hne2⟩
      dsimp only [g]
      split_ifs
      apply Subtype.ext; refine Equiv.ext fun z ↦ ?_
      rw [switchPairing_apply, hx₁_eq, hy₁_eq, hP'x1, hP'y1]
      by_cases hz1 : z = x₁
      · subst hz1; simp
      · by_cases hz2 : z = P.1 x₁
        · subst hz2; simp [hy1x1, P.2.1]
        · by_cases hz3 : z = x₂
          · subst hz3; simp [h12.symm, hy1x2.symm]
          · by_cases hz4 : z = P.1 x₂
            · subst hz4; simp [h12'.symm, hy1y2.symm, hy2x2, P.2.1]
            · simp only [hz1, hz2, hz3, hz4, ↓reduceIte]
              rw [hP'eq, switchPairing_apply]
              simp [hz1, hz3, hz2, hz4]
    exact hsurj.trans hChoices_card.le
  have hdc := card_le_of_bipartite_degrees (pairingLevel n d 0 m) (pairingLevel n d 0 (m - 1)) R
    (m * (n * d / 2)) ((n * d / 2) * d ^ 2) hforw hback
  have hpos_half : 0 < n * d / 2 := by
    have : 2 ≤ n * d := by nlinarith
    omega
  have hstep : m * (pairingLevel n d 0 m).card * (n * d / 2) ≤
      d ^ 2 * (pairingLevel n d 0 (m - 1)).card * (n * d / 2) := by
    calc m * (pairingLevel n d 0 m).card * (n * d / 2)
        = m * (n * d / 2) * (pairingLevel n d 0 m).card := by ring
      _ ≤ (n * d / 2) * d ^ 2 * (pairingLevel n d 0 (m - 1)).card := hdc
      _ = d ^ 2 * (pairingLevel n d 0 (m - 1)).card * (n * d / 2) := by ring
  exact Nat.le_of_mul_le_mul_right hstep hpos_half

private theorem iter_ratio_le (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (K : ℕ)
    (hstep : ∀ k < K, ((k + 1 : ℕ) : ℝ) * f (k + 1) ≤ c * f k) :
    ∀ k ≤ K, f k ≤ (c ^ k / (k.factorial : ℝ)) * f 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k' ih =>
    intro hk
    have hkpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
    have h1 := hstep k' (by omega)
    have hih := ih (by omega)
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    calc f (k' + 1) ≤ c * f k' / ((k' + 1 : ℕ) : ℝ) := (le_div_iff₀ hkpos).mpr (by linarith)
      _ ≤ c * ((c ^ k' / (k'.factorial : ℝ)) * f 0) / ((k' + 1 : ℕ) : ℝ) := by gcongr
      _ = c ^ k' * c / (((k' + 1 : ℕ) : ℝ) * (k'.factorial : ℝ)) * f 0 := by ring

/-- Iterated switching bound for any level `(ℓ, m)` with `ℓ + 2 * m ≤ n * d / 8`:
`|P(ℓ, m)| ≤ (d^ℓ / ℓ!) * ((d^2)^m / m!) * |P(0, 0)|`. -/
theorem card_pairingLevel_le {n d ℓ m : ℕ} (hd : 1 ≤ d) (hn : 48 * d ≤ n)
    (hbound : ℓ + 2 * m ≤ n * d / 8) :
    ((pairingLevel n d ℓ m).card : ℝ) ≤
      ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * (((d : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) *
        ((pairingLevel n d 0 0).card : ℝ) := by
  have hloop := iter_ratio_le (fun k ↦ ((pairingLevel n d k m).card : ℝ)) (d : ℝ) (by positivity) ℓ
    (fun k hk ↦ by
      have h1 := card_pairingLevel_loop_le (n := n) (d := d) (ℓ := k + 1) (m := m) hd hn (by omega)
      simpa [Nat.add_sub_cancel] using (Nat.cast_le (α := ℝ)).mpr h1) ℓ le_rfl
  have hpar := iter_ratio_le (fun k ↦ ((pairingLevel n d 0 k).card : ℝ)) ((d : ℝ) ^ 2)
    (by positivity) m (fun k hk ↦ by
      have h1 := card_pairingLevel_par_le (n := n) (d := d) (m := k + 1) hd hn (by omega)
      simpa [Nat.add_sub_cancel] using (Nat.cast_le (α := ℝ)).mpr h1) m le_rfl
  calc ((pairingLevel n d ℓ m).card : ℝ)
      ≤ ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ((pairingLevel n d 0 m).card : ℝ) := hloop
    _ ≤ ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) *
          ((((d : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) * ((pairingLevel n d 0 0).card : ℝ)) := by
        gcongr
    _ = ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * (((d : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) *
          ((pairingLevel n d 0 0).card : ℝ) := by ring

/-- Explicit simplicity probability lower bound for the regular configuration model:
for all `1 ≤ d`, `48 * d ≤ n`, and `2 ∣ n * d`,
`Pr_{P ∈ P_{n,d}}[IsSimplePairing P] ≥ (1 / 2) * exp (-d - d^2)`. -/
theorem simple_pairing_prob_ge {n d : ℕ} (hd : 1 ≤ d) (hn : 48 * d ≤ n) (heven : 2 ∣ n * d) :
    (1 / 2 : ℝ) * Real.exp (-(d : ℝ) - (d : ℝ) ^ 2) ≤
      uniformProb (IsSimplePairing (n := n) (d := d)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnd6 : 6 ≤ n * d := by nlinarith
  obtain ⟨m₀, hm₀⟩ := heven
  have hcard : Fintype.card (Fin n × Fin d) = 2 * m₀ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm₀]
  have : Nonempty (RegularPairing n d) := nonempty_pairing hcard
  have hPcard_pos : (0 : ℝ) < (Fintype.card (RegularPairing n d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let K : ℕ := n * d / 8
  have hK_ge : (5 : ℝ) * (d : ℝ) ^ 2 ≤ (K : ℝ) := by
    have h1 : 5 * d ^ 2 ≤ K := by
      have : 40 * d ^ 2 + 8 ≤ n * d := by nlinarith
      omega
    exact_mod_cast h1
  have hexp_comb :
      uniformExpect (fun P : RegularPairing n d ↦ (loopCount P : ℝ) + 2 * (excessMult P : ℝ)) ≤
        (5 / 2 : ℝ) * (d : ℝ) ^ 2 := by
    have hlin :
        uniformExpect (fun P : RegularPairing n d ↦ (loopCount P : ℝ) + 2 * (excessMult P : ℝ)) =
          uniformExpect (fun P : RegularPairing n d ↦ (loopCount P : ℝ)) +
            2 * uniformExpect (fun P : RegularPairing n d ↦ (excessMult P : ℝ)) := by
      simp only [uniformExpect_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hlin]
    have hl := expect_loopCount_le hn1 hd ⟨m₀, hm₀⟩
    have hm := expect_excessMult_le hd hnd6 ⟨m₀, hm₀⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have htail :
      uniformProb (fun P : RegularPairing n d ↦ K < loopCount P + 2 * excessMult P) ≤ 1 / 2 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hmarkov := uniformProb_ge_le_expect_div (α := RegularPairing n d)
      (f := fun P ↦ (loopCount P : ℝ) + 2 * (excessMult P : ℝ))
      (fun P ↦ by positivity) hK_pos
    have hmono :
        uniformProb (fun P : RegularPairing n d ↦ K < loopCount P + 2 * excessMult P) ≤
          uniformProb (fun P : RegularPairing n d ↦
            (K : ℝ) ≤ (loopCount P : ℝ) + 2 * (excessMult P : ℝ)) := by
      refine uniformProb_mono fun P hlt ↦ ?_
      have hR : (K : ℝ) < ((loopCount P + 2 * excessMult P : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      push_cast at hR
      exact hR.le
    calc uniformProb (fun P : RegularPairing n d ↦ K < loopCount P + 2 * excessMult P)
        ≤ uniformExpect (fun P : RegularPairing n d ↦
            (loopCount P : ℝ) + 2 * (excessMult P : ℝ)) / (K : ℝ) := hmono.trans hmarkov
      _ ≤ ((5 / 2 : ℝ) * (d : ℝ) ^ 2) / (K : ℝ) :=
          div_le_div_of_nonneg_right hexp_comb hK_pos.le
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hK_pos]; linarith
  have hgood_prob :
      (1 / 2 : ℝ) ≤
        uniformProb (fun P : RegularPairing n d ↦ loopCount P + 2 * excessMult P ≤ K) := by
    have hc := uniformProb_not (α := RegularPairing n d)
      (fun P : RegularPairing n d ↦ K < loopCount P + 2 * excessMult P)
    have heq : (fun P : RegularPairing n d ↦ ¬ (K < loopCount P + 2 * excessMult P)) =
        (fun P : RegularPairing n d ↦ loopCount P + 2 * excessMult P ≤ K) := by
      ext P; exact not_lt
    rw [heq] at hc
    linarith
  have hpart_card :
      ((Finset.univ.filter fun P : RegularPairing n d ↦
          loopCount P + 2 * excessMult P ≤ K).card : ℝ) ≤
      Real.exp ((d : ℝ) + (d : ℝ) ^ 2) * ((pairingLevel n d 0 0).card : ℝ) := by
    have hsum_eq :
        (Finset.univ.filter fun P : RegularPairing n d ↦
            loopCount P + 2 * excessMult P ≤ K).card =
        ∑ ℓ ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          if ℓ + 2 * m ≤ K then (pairingLevel n d ℓ m).card else 0 := by
      rw [Finset.card_filter]
      have h1 : ∀ P : RegularPairing n d,
          (if loopCount P + 2 * excessMult P ≤ K then 1 else 0) =
          ∑ ℓ ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
            if ℓ + 2 * m ≤ K ∧ loopCount P = ℓ ∧ excessMult P = m then 1 else 0 := by
        intro P
        by_cases hP : loopCount P + 2 * excessMult P ≤ K
        · simp only [hP, ↓reduceIte]
          have hℓ_mem : loopCount P ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
          have hm_mem : excessMult P ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (loopCount P)]
          · rw [Finset.sum_eq_single (excessMult P)]
            · simp [hP]
            · intro m _ hm; simp [Ne.symm hm]
            · intro hc; exact absurd hm_mem hc
          · intro ℓ _ hℓ
            exact Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hℓ]
          · intro hc; exact absurd hℓ_mem hc
        · simp only [hP, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
          have hnot : ¬ (ℓ + 2 * m ≤ K ∧ loopCount P = ℓ ∧ excessMult P = m) := by
            rintro ⟨hle, rfl, rfl⟩; exact hP hle
          simp [hnot]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hlm : ℓ + 2 * m ≤ K
      · simp only [hlm, ↓reduceIte, true_and]
        unfold pairingLevel; rw [Finset.card_filter]
      · simp [hlm]
    rw [hsum_eq, Nat.cast_sum]
    calc ∑ ℓ ∈ Finset.range (K + 1),
            ((∑ m ∈ Finset.range (K + 1),
              if ℓ + 2 * m ≤ K then (pairingLevel n d ℓ m).card else 0 : ℕ) : ℝ)
        = ∑ ℓ ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
            if ℓ + 2 * m ≤ K then ((pairingLevel n d ℓ m).card : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      _ ≤ ∑ ℓ ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
            ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * (((d : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) *
              ((pairingLevel n d 0 0).card : ℝ) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
          split_ifs with hlm
          · exact card_pairingLevel_le hd hn hlm
          · positivity
      _ = (∑ ℓ ∈ Finset.range (K + 1), (d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) *
            (∑ m ∈ Finset.range (K + 1), ((d : ℝ) ^ 2) ^ m / (m.factorial : ℝ)) *
            ((pairingLevel n d 0 0).card : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ Real.exp (d : ℝ) * Real.exp ((d : ℝ) ^ 2) * ((pairingLevel n d 0 0).card : ℝ) := by
          have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (K + 1)
          have h2 := Real.sum_le_exp_of_nonneg (sq_nonneg (d : ℝ)) (K + 1)
          have hprod := mul_le_mul h1 h2
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
      _ = Real.exp ((d : ℝ) + (d : ℝ) ^ 2) * ((pairingLevel n d 0 0).card : ℝ) := by
          rw [Real.exp_add]
  have hlevel00 :
      pairingLevel n d 0 0 = Finset.univ.filter (IsSimplePairing (n := n) (d := d)) := by
    ext P; simp [pairingLevel, isSimplePairing_iff_counts_zero]
  rw [uniformProb_eq] at hgood_prob ⊢
  rw [hlevel00] at hpart_card
  set E : ℝ := Real.exp ((d : ℝ) + (d : ℝ) ^ 2)
  set pS : ℝ := ((Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card : ℝ) /
    (Fintype.card (RegularPairing n d) : ℝ)
  have h1 : (1 / 2 : ℝ) ≤ E * pS := by
    calc (1 / 2 : ℝ) ≤ _ := hgood_prob
      _ ≤ (E * ((Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card : ℝ)) /
            (Fintype.card (RegularPairing n d) : ℝ) :=
          div_le_div_of_nonneg_right hpart_card hPcard_pos.le
      _ = E * pS := by ring
  have hexp_neg : Real.exp (-(d : ℝ) - (d : ℝ) ^ 2) = E⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hpos_e : 0 < E := Real.exp_pos _
  rw [hexp_neg]
  calc (1 / 2 : ℝ) * E⁻¹ ≤ (E * pS) * E⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hpos_e).le
    _ = pS := by field_simp

/-- Positivity of `uniformProb IsSimplePairing` for `1 ≤ d`, `48 * d ≤ n`, `2 ∣ n * d`. -/
theorem simple_pairing_prob_pos {n d : ℕ} (hd : 1 ≤ d) (hn : 48 * d ≤ n) (heven : 2 ∣ n * d) :
    0 < uniformProb (IsSimplePairing (n := n) (d := d)) :=
  lt_of_lt_of_le (by positivity) (simple_pairing_prob_ge hd hn heven)

/-- Existence of $d$-regular simple graphs on `Fin n` for `1 ≤ d`, `48 * d ≤ n`, `2 ∣ n * d`. -/
theorem nonempty_regularGraph {n d : ℕ} (hd : 1 ≤ d) (hn : 48 * d ≤ n) (heven : 2 ∣ n * d) :
    Nonempty (RegularGraph n d) := by
  have hpos := simple_pairing_prob_pos hd hn heven
  rw [uniformProb_eq] at hpos
  have hcpos : 0 < (Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card := by
    by_contra h0
    have hc : (Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card = 0 := by omega
    rw [hc] at hpos; simp at hpos
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hcpos
  have hsimp : IsSimplePairing P := (Finset.mem_filter.mp hP).2
  exact ⟨⟨pairingGraph P hsimp, pairingGraph_isDRegular P hsimp⟩⟩

end Papers.arxiv_2011_13420

end
