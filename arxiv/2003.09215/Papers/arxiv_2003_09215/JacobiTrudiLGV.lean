module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
public import Papers.arxiv_2003_09215.LatticeGraph
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Jacobi–Trudi Identity via LGV and Step 1 Reduction (`arXiv:2003.09215`)

Formalization of Section 1 (, lines 71–105) and Section 3 Step 1
(lines 179–192) of Rui Xiong, *Schur Polynomials through Lindström Gessel Viennot Lemma*
(`arXiv:2003.09215v1`, `SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

1. **Jacobi–Trudi lattice edge weights and single-path counts**:
   `jacobiTrudiWeight`, `latticePathWeightSum_jacobiTrudiWeight_eq_completeHomog`,
   `latticePathWeightSum_jacobiTrudiWeight_eq_aeval_hsymmInt`.
2. **Jacobi–Trudi endpoints, enclosing box, and determinant reversal**:
   `jtSource`, `jtTarget`, `jtBox`, `det_latticePathWeightSum_jacobiTrudiWeight_eq_det_hsymmInt`.
3. **Planar crossing, order-preservation, and tableau bijection**:
   `not_areVertexDisjoint_of_cross`, `not_isNonIntersecting_jt_of_ne_one`,
   `jtNonIntersectingEquivBoundedSSYT`, `aeval_diagramSchurPoly_eq_det_hsymmInt`.
4. **Section 3 Step 1 reduction**:
   `step1Source`, `fst_eq_of_mem_vertices_jt_of_snd_lt`, `step1Source_mem_vertices_jt`,
   `add_ge_of_mem_vertices_step1`, `mainWeight_eq_jacobiTrudiWeight_of_add_ge`,
   `det_latticePathWeightSum_mainWeight_step1Source_eq`.

## Source correspondence

* Section 1 (, lines 78–104):
  `jacobiTrudiWeight`, `latticePathWeightSum_jacobiTrudiWeight_eq_aeval_hsymmInt`,
  `det_latticePathWeightSum_jacobiTrudiWeight_eq_det_hsymmInt`,
  `not_isNonIntersecting_jt_of_ne_one`, `jtNonIntersectingEquivBoundedSSYT`,
  `aeval_diagramSchurPoly_eq_det_hsymmInt`.
* Section 3 Step 1 (lines 179–192):
  `step1Source`, `fst_eq_of_mem_vertices_jt_of_snd_lt`, `step1Source_mem_vertices_jt`,
  `add_ge_of_mem_vertices_step1`, `mainWeight_eq_jacobiTrudiWeight_of_add_ge`,
  `det_latticePathWeightSum_mainWeight_step1Source_eq`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  Section 1 (, lines 80 and 101) writes the Jacobi–Trudi matrix entry
  as $h_{\lambda_i + i - j}$ instead of $h_{\lambda_i - i + j}$; with $a_k = (k, 1)$ and
  $b_l = (l + \lambda_{n+1-l}, n)$, the total path weight from $a_k$ to $b_l$ is
  $h_{\lambda_{n+1-l} + l - k} = h_{\lambda_i - i + j}$ under $i = n + 1 - l$, $j = n + 1 - k$.
* In Section 3 Step 1 (line 191), the region where `mainWeight` under
  $0 = x_{n+1} = x_{n+2} = \cdots$ coincides with `jacobiTrudiWeight` is written
  $\{(i, j) : i + j \geq n\}$, whereas the horizontal arc $(i, j) \to (i + 1, j)$ carries weight
  $x_j - x_{i+j}$ and thus matches $x_j$ on $\{(i, j) : i + j \geq n + 1\}$.
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

/-! ### Section 1: Jacobi–Trudi edge weights and single-path evaluation -/

section SinglePath

/-- Section 1 lattice edge weight `jacobiTrudiWeight x`: assigns `x j` to horizontal arcs
`(i, j) → (i + 1, j)` and `1` to vertical arcs `(i, j) → (i, j + 1)`. -/
def jacobiTrudiWeight {R : Type*} [Ring R] (x : ℤ → R) (u v : ℤ × ℤ) : R :=
  if v.1 = u.1 + 1 then x u.2 else 1

theorem jacobiTrudiWeight_def {R : Type*} [Ring R] (x : ℤ → R) (u v : ℤ × ℤ) :
    jacobiTrudiWeight x u v = if v.1 = u.1 + 1 then x u.2 else 1 := rfl

@[simp, grind =]
theorem jacobiTrudiWeight_right {R : Type*} [Ring R] (x : ℤ → R) (i j : ℤ) :
    jacobiTrudiWeight x (i, j) (i + 1, j) = x j := by simp [jacobiTrudiWeight_def]

@[simp, grind =]
theorem jacobiTrudiWeight_up {R : Type*} [Ring R] (x : ℤ → R) (i j : ℤ) :
    jacobiTrudiWeight x (i, j) (i, j + 1) = 1 := by
  simp [jacobiTrudiWeight_def, show i ≠ i + 1 by omega]

/-- Total weight of lattice paths from `(a, 1)` to `(a + d, n + 1)` under `jacobiTrudiWeight x`
equals the complete homogeneous symmetric function of degree `d` in `x 1, …, x (n + 1)`. -/
theorem latticePathWeightSum_jacobiTrudiWeight_eq_completeHomog {R : Type*} [CommRing R]
    (x : ℤ → R) (n : ℕ) (a : ℤ) (d : ℕ) :
    latticePathWeightSum (jacobiTrudiWeight x) (a, 1) (a + d, (n : ℤ) + 1) =
      Finset.completeHomog (Finset.Icc (1 : ℤ) ((n : ℤ) + 1)) x d := by
  induction n generalizing d with
  | zero =>
    have hIcc : Finset.Icc (1 : ℤ) ((0 : ℕ) + 1) = {(1 : ℤ)} := by decide
    rw [hIcc, Finset.completeHomog_singleton, Nat.cast_zero, zero_add]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 by push_cast; ring,
        latticePathWeightSum_rec_target_of_snd_eq (jacobiTrudiWeight x) (by omega),
        show (a + (d : ℤ) + 1 - 1 : ℤ) = a + d by ring, jacobiTrudiWeight_right, ih, pow_succ]
  | succ n ihn =>
    induction d with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 by push_cast; ring,
        latticePathWeightSum_rec_target_of_fst_eq (jacobiTrudiWeight x) (by omega),
        show ((n : ℤ) + 1 + 1 - 1 : ℤ) = (n : ℤ) + 1 by ring, jacobiTrudiWeight_up, mul_one]
      simpa using ihn 0
    | succ d ihd =>
      have hne : (a, (1 : ℤ)) ≠ (a + ((d + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ) + 1) :=
        fun h ↦ by have := congrArg Prod.fst h; omega
      have hx_step : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
      have hy_step : ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 := by push_cast; ring
      rw [latticePathWeightSum_rec_target (jacobiTrudiWeight x) hne,
        show a + ((d + 1 : ℕ) : ℤ) - 1 = a + d by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) + 1 - 1 = (n : ℤ) + 1 by push_cast; ring,
        hx_step, hy_step, jacobiTrudiWeight_right, jacobiTrudiWeight_up, mul_one]
      have h1 := ihd; rw [hy_step] at h1
      have h2 := ihn (d + 1); rw [hx_step] at h2
      have hins : Finset.Icc (1 : ℤ) (((n : ℤ) + 1) + 1) =
          insert (((n : ℤ) + 1) + 1) (Finset.Icc (1 : ℤ) ((n : ℤ) + 1)) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, h2, hins, Finset.completeHomog_insert_succ (by simp) x d]; ring

/-- For `1 ≤ n` and `a, b : ℤ`, the total lattice path weight from `(a, 1)` to `(b, n)` under
`jacobiTrudiWeight x` equals `TauCeti.hsymmInt (Fin n) R (b - a)` evaluated at
`i ↦ x (i + 1)`. -/
theorem latticePathWeightSum_jacobiTrudiWeight_eq_aeval_hsymmInt {R : Type*} [CommRing R]
    (x : ℤ → R) {n : ℕ} (hn : 1 ≤ n) (a b : ℤ) :
    latticePathWeightSum (jacobiTrudiWeight x) (a, 1) (b, n) =
      MvPolynomial.aeval (fun i : Fin n ↦ x ((i : ℤ) + 1))
        (TauCeti.hsymmInt (Fin n) R (b - a)) := by
  by_cases hab : a ≤ b
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    let d : ℕ := (b - a).toNat
    have hd : b = a + (d : ℤ) := by
      have : (d : ℤ) = b - a := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hab); omega
    rw [hd, show ((1 + m : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
      latticePathWeightSum_jacobiTrudiWeight_eq_completeHomog x m a d]
    let e : Fin (1 + m) ↪ ℤ :=
      ⟨fun i ↦ (i : ℤ) + 1, fun _ _ h ↦ Fin.ext (by dsimp at h; omega)⟩
    have hmap :
        (Finset.univ : Finset (Fin (1 + m))).map e = Finset.Icc (1 : ℤ) ((m : ℤ) + 1) := by
      ext z; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩; have := i.isLt; change 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (m : ℤ) + 1; omega
      · rintro ⟨hz1, hz2⟩; refine ⟨⟨(z - 1).toNat, by omega⟩, ?_⟩
        change (((z - 1).toNat : ℕ) : ℤ) + 1 = z; omega
    rw [← hmap, Finset.completeHomog_map, Finset.completeHomog_univ_eq_eval_hsymm,
      TauCeti.hsymmInt_of_nonneg (by omega), show (a + (d : ℤ) - a).toNat = d by omega]; rfl
  · rw [latticePathWeightSum_eq_zero_of_fst_lt (jacobiTrudiWeight x) (by dsimp; omega),
      TauCeti.hsymmInt_of_neg (by omega), map_zero]

end SinglePath

/-! ### Jacobi–Trudi endpoints, enclosing box, and determinant reversal -/

section JTEndpoints

/-- Source vertices `a_i = (i + 1, 1)` (`0 ≤ i < n`) for the Jacobi–Trudi LGV network. -/
abbrev jtSource {n : ℕ} (i : Fin n) : ℤ × ℤ := ((i : ℤ) + 1, 1)

/-- Target vertices `b_j = (j + 1 + μ_{n - 1 - j}, n)` (`0 ≤ j < n`) for the Jacobi–Trudi LGV
network. -/
abbrev jtTarget (n : ℕ) (μ : YoungDiagram) (j : Fin n) : ℤ × ℤ :=
  ((j : ℤ) + 1 + (μ.rowLen (n - 1 - (j : ℕ)) : ℤ), (n : ℤ))

/-- Enclosing grid box `[1, n + μ_0] × [1, n]` for the Jacobi–Trudi LGV network. -/
abbrev jtBox (n : ℕ) (μ : YoungDiagram) : Finset (ℤ × ℤ) :=
  latticeBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))

/-- Equivalence between lattice walks and box-digraph walks inside `jtBox n μ`. -/
abbrev jtBoxWalkEquiv {n : ℕ} (μ : YoungDiagram) {u v : ℤ × ℤ}
    (hu : u ∈ jtBox n μ) (hv : v ∈ jtBox n μ) :=
  latticeWalkEquivBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ)) hu hv

theorem jtSource_mem_jtBox {n : ℕ} (μ : YoungDiagram) (i : Fin n) : jtSource i ∈ jtBox n μ := by
  rw [mem_latticeBox, jtSource]; have hi := i.isLt; omega

theorem jtTarget_mem_jtBox {n : ℕ} (μ : YoungDiagram) (j : Fin n) :
    jtTarget n μ j ∈ jtBox n μ := by
  rw [mem_latticeBox, jtTarget]; have hj := j.isLt
  have hrow : μ.rowLen (n - 1 - (j : ℕ)) ≤ μ.rowLen 0 :=
    μ.rowLen_anti 0 (n - 1 - (j : ℕ)) (Nat.zero_le _)
  omega

/-- Reversing both row and column indices via `Fin.revPerm` identifies the determinant of
`latticePathWeightSum (jacobiTrudiWeight x) (jtSource i) (jtTarget n μ j)` with the Jacobi–Trudi
determinant `det (h_{μ_i - i + j})`. -/
theorem det_latticePathWeightSum_jacobiTrudiWeight_eq_det_hsymmInt {R : Type*} [CommRing R]
    (x : ℤ → R) (n : ℕ) (μ : YoungDiagram) :
    (Matrix.of fun i j : Fin n ↦
        latticePathWeightSum (jacobiTrudiWeight x) (jtSource i) (jtTarget n μ j)).det =
      (Matrix.of fun i j : Fin n ↦
        MvPolynomial.aeval (fun k : Fin n ↦ x ((k : ℤ) + 1))
          (TauCeti.hsymmInt (Fin n) R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))).det := by
  cases n with
  | zero => simp
  | succ m =>
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦
      latticePathWeightSum (jacobiTrudiWeight x) (jtSource i) (jtTarget (m + 1) μ j)
    let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦
      MvPolynomial.aeval (fun k : Fin (m + 1) ↦ x ((k : ℤ) + 1))
        (TauCeti.hsymmInt (Fin (m + 1)) R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))
    have hsub : M₁.submatrix Fin.revPerm Fin.revPerm = M₂.transpose := by
      ext i j
      simp only [M₁, M₂, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.revPerm_apply, jtSource, jtTarget]
      rw [latticePathWeightSum_jacobiTrudiWeight_eq_aeval_hsymmInt x (by omega)]
      congr 2
      have hi : (Fin.rev i : ℕ) = m - (i : ℕ) := by rw [Fin.val_rev]; omega
      have hj : (Fin.rev j : ℕ) = m - (j : ℕ) := by rw [Fin.val_rev]; omega
      have hidx : m + 1 - 1 - (Fin.rev j : ℕ) = (j : ℕ) := by have := j.isLt; omega
      rw [hidx, hi, hj]; have := i.isLt; have := j.isLt; omega
    calc
      M₁.det = (M₁.submatrix Fin.revPerm Fin.revPerm).det :=
        (Matrix.det_submatrix_equiv_self Fin.revPerm M₁).symm
      _ = M₂.transpose.det := congrArg Matrix.det hsub
      _ = M₂.det := Matrix.det_transpose M₂

end JTEndpoints

/-! ### Discrete planar lattice crossing and order-preservation (`σ = 1`) -/

section PlanarCrossing

/-- Local quiver instance on `ℤ × ℤ` for planar crossing proofs. -/
local instance instQuiverLatticeCross : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩

lemma mem_vertices_of_mem_arrows {u v z z' : ℤ × ℤ}
    {p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v}
    {e : latticeDigraph.AdjHom z z'} (he : ⟨z, ⟨z', e⟩⟩ ∈ p.arrows) :
    z ∈ p.vertices ∧ z' ∈ p.vertices := by
  obtain ⟨p₁, p₂, hp⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  rw [hp, TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp]
  exact ⟨List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl rfl))),
    List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr (Quiver.Path.start_mem_vertices p₂))))⟩

/-- **Planar lattice crossing**: if two directed lattice walks `p` (from `u₁` to `v₁`) and `q`
(from `u₂` to `v₂`) start on the same horizontal line (`u₁.2 = u₂.2`) with `u₁.1 < u₂.1` and end
on the same horizontal line (`v₁.2 = v₂.2`) with `v₂.1 < v₁.1`, they must share a vertex. -/
theorem not_areVertexDisjoint_of_cross {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u₁ v₁)
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom u₂ v₂)
    (hu₂ : u₁.2 = u₂.2) (hv₂ : v₁.2 = v₂.2) (hu₁ : u₁.1 < u₂.1) (hv₁ : v₂.1 < v₁.1) :
    ¬ TauCeti.AreVertexDisjoint p q := by
  intro hdisj
  let S : Set (ℤ × ℤ) := {z | ∃ w ∈ q.vertices, z.2 = w.2 ∧ w.1 ≤ z.1}
  have hu₁_not : u₁ ∉ S := fun ⟨w, hw, _, hwx⟩ ↦ by
    have := (fst_le_of_mem_vertices_latticeWalk q hw).1; omega
  have hv₁_mem : v₁ ∈ S := ⟨v₂, Quiver.Path.end_mem_vertices q, hv₂, le_of_lt hv₁⟩
  obtain ⟨z, z', e, he_mem, hz_not, hz'_mem⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem
      (C := Sᶜ) p hu₁_not (not_not.mpr hv₁_mem)
  change z ∉ S at hz_not; rw [Set.mem_compl_iff, not_not] at hz'_mem
  obtain ⟨w', hw'_mem, hw'_y, hw'_x⟩ := hz'_mem
  obtain ⟨hz_mem_p, hz'_mem_p⟩ := mem_vertices_of_mem_arrows he_mem
  rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hle : w'.1 ≤ z.1 := by
      by_contra hgt
      exact TauCeti.areVertexDisjoint_iff.mp hdisj z' hz'_mem_p
        ((Prod.ext (by omega) (by omega) : w' = z') ▸ hw'_mem)
    exact hz_not ⟨w', hw'_mem, by omega, hle⟩
  · obtain ⟨q₁, q₂, hq_eq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices q hw'_mem
    have hu₂_le : u₂.2 ≤ z.2 := by
      have := (snd_le_of_mem_vertices_latticeWalk p hz_mem_p).1; omega
    obtain ⟨a, b, eq_arr, heq_mem, ha_le, hb_gt⟩ :=
      TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem
        (C := {x : ℤ × ℤ | x.2 ≤ z.2}) q₁ hu₂_le (by dsimp; omega)
    change a.2 ≤ z.2 at ha_le; change ¬ (b.2 ≤ z.2) at hb_gt
    rcases (latticeDigraph_adj _ _).mp eq_arr.down with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · exact hb_gt (ha2 ▸ ha_le)
    · obtain ⟨ha_mem_q₁, hb_mem_q₁⟩ := mem_vertices_of_mem_arrows heq_mem
      have hb_le_w' : b.1 ≤ w'.1 := (fst_le_of_mem_vertices_latticeWalk q₁ hb_mem_q₁).2
      have ha_mem_q : a ∈ q.vertices := by
        obtain ⟨r₁, r₂, hr⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices q₁ ha_mem_q₁
        rw [show q = r₁.comp (r₂.comp q₂) by rw [hq_eq, hr, Quiver.Path.comp_assoc],
          TauCeti.ArrowWalk.vertices_comp, List.mem_append]
        exact .inr (Quiver.Path.start_mem_vertices (r₂.comp q₂))
      exact hz_not ⟨a, ha_mem_q, by omega, by omega⟩

private lemma exists_inversion_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i j : Fin n, i < j ∧ σ j < σ i := by
  by_contra hno; push Not at hno
  have hmono : Monotone σ := fun i j hij ↦ (eq_or_lt_of_le hij).elim (· ▸ le_rfl) (hno i j)
  have hid := StrictMono.id_le (hmono.strictMono_of_injective σ.injective)
  refine hσ (Equiv.ext fun i ↦ ?_); by_contra hne
  have hlt : Finset.sum Finset.univ (fun k : Fin n ↦ (k : ℕ)) <
      Finset.sum Finset.univ (fun k : Fin n ↦ (σ k : ℕ)) :=
    Finset.sum_lt_sum (fun k _ ↦ hid k)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hid i) (Fin.val_ne_of_ne (Ne.symm hne))⟩
  exact hlt.ne (Equiv.sum_comp σ (fun k : Fin n ↦ (k : ℕ))).symm

/-- **Order-preservation for Jacobi–Trudi LGV**: if `σ ≠ 1`, no path tuple from `jtSource` to
`jtTarget n μ ∘ σ` in `latticeBoxDigraph` is non-intersecting. -/
theorem not_isNonIntersecting_jt_of_ne_one {n : ℕ} (μ : YoungDiagram)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom
      (fun i ↦ ⟨jtSource i, jtSource_mem_jtBox μ i⟩)
      (fun j ↦ ⟨jtTarget n μ j, jtTarget_mem_jtBox μ j⟩) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  intro hnon
  obtain ⟨i, j, hij, hσij⟩ := exists_inversion_of_ne_one hσ
  let p := (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ i) (jtTarget_mem_jtBox μ (σ i))).symm (P i)
  let q := (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ j) (jtTarget_mem_jtBox μ (σ j))).symm (P j)
  have hdisj : TauCeti.AreVertexDisjoint p q :=
    (areVertexDisjoint_latticeWalkEquivBox_iff (1, 1)
      ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ)) (jtSource_mem_jtBox μ i)
      (jtTarget_mem_jtBox μ (σ i)) (jtSource_mem_jtBox μ j)
      (jtTarget_mem_jtBox μ (σ j)) p q).mp (by simpa [p, q] using hnon hij.ne)
  have hrow : μ.rowLen (n - 1 - (σ j : ℕ)) ≤ μ.rowLen (n - 1 - (σ i : ℕ)) :=
    μ.rowLen_anti _ _ (by omega)
  exact not_areVertexDisjoint_of_cross p q rfl rfl
    (by dsimp [jtSource]; omega) (by dsimp [jtTarget]; omega) hdisj

end PlanarCrossing

/-! ### Bijection between non-intersecting path tuples (`σ = 1`) and `TauCeti.BoundedSSYT` -/

section TableauBijection

/-- Local quiver instance on `ℤ × ℤ` for tableau walk bijection proofs. -/
local instance instQuiverLatticeTab : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩

/-- Vertical lattice walk of `k` north steps from `(x, y₁)` to `(x, y₁ + k)`. -/
def vertWalkAux (x y₁ : ℤ) :
    (k : ℕ) → TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y₁) (x, y₁ + k)
  | 0 => TauCeti.ArrowWalk.castTarget (show (x, y₁) = (x, y₁ + (0 : ℕ)) by simp)
      (TauCeti.ArrowWalk.nil (x, y₁) : TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y₁) (x, y₁))
  | k + 1 =>
    (vertWalkAux x y₁ k).cons
      (⟨Or.inr ⟨rfl, by push_cast; ring⟩⟩ :
        latticeDigraph.AdjHom (x, y₁ + (k : ℤ)) (x, y₁ + ((k + 1 : ℕ) : ℤ)))

/-- Vertical lattice walk from `(x, y₁)` to `(x, y₂)` for `y₁ ≤ y₂`. -/
def vertWalk (x y₁ y₂ : ℤ) (h : y₁ ≤ y₂) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y₁) (x, y₂) :=
  TauCeti.ArrowWalk.castTarget
    (show (x, y₁ + ((y₂ - y₁).toNat : ℤ)) = (x, y₂) by
      have hk : ((y₂ - y₁).toNat : ℤ) = y₂ - y₁ := Int.toNat_of_nonneg (Int.sub_nonneg.mpr h)
      exact Prod.ext rfl (by omega))
    (vertWalkAux x y₁ (y₂ - y₁).toNat)

/-- Single horizontal east step `(x, y) → (x + 1, y)`. -/
def eastStep (x y : ℤ) : TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y) (x + 1, y) :=
  (TauCeti.ArrowWalk.nil (x, y) : TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y) (x, y)).cons
    ⟨Or.inl ⟨rfl, rfl⟩⟩

theorem eastStep_def (x y : ℤ) :
    eastStep x y =
      (TauCeti.ArrowWalk.nil (x, y) : TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y) (x, y)).cons
        (⟨Or.inl ⟨rfl, rfl⟩⟩ : latticeDigraph.AdjHom (x, y) (x + 1, y)) := rfl

private lemma latticeWalkWeight_vertWalkAux {R : Type*} [CommRing R] (x : ℤ → R)
    (u y₁ : ℤ) (k : ℕ) :
    latticeWalkWeight (jacobiTrudiWeight x) (vertWalkAux u y₁ k) = 1 := by
  induction k with
  | zero => simp [vertWalkAux]
  | succ k ih =>
    simp only [vertWalkAux, latticeWalkWeight_cons, ih, one_mul, jacobiTrudiWeight_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma latticeWalkWeight_vertWalk {R : Type*} [CommRing R] (x : ℤ → R)
    (u y₁ y₂ : ℤ) (h : y₁ ≤ y₂) :
    latticeWalkWeight (jacobiTrudiWeight x) (vertWalk u y₁ y₂ h) = 1 := by
  simp [vertWalk, latticeWalkWeight_vertWalkAux]

private lemma mem_vertices_vertWalkAux_iff (u y₁ : ℤ) (k : ℕ) (z : ℤ × ℤ) :
    z ∈ (vertWalkAux u y₁ k).vertices ↔ z.1 = u ∧ y₁ ≤ z.2 ∧ z.2 ≤ y₁ + k := by
  induction k with
  | zero =>
    simp only [vertWalkAux, TauCeti.ArrowWalk.vertices_castTarget, TauCeti.ArrowWalk.vertices_nil,
      List.mem_singleton, Nat.cast_zero, add_zero]
    exact ⟨fun h ↦ h ▸ ⟨rfl, le_rfl, le_rfl⟩, fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (by omega)⟩
  | succ k ih =>
    simp only [vertWalkAux, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨h1, h2, h3⟩ | rfl)
      · exact ⟨h1, h2, by push_cast; omega⟩
      · exact ⟨rfl, by push_cast; omega, le_rfl⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases htop : z.2 = y₁ + ((k + 1 : ℕ) : ℤ)
      · exact .inr (Prod.ext h1 htop)
      · exact .inl ⟨h1, h2, by push_cast at h3 htop; omega⟩

lemma mem_vertices_vertWalk_iff (u y₁ y₂ : ℤ) (h : y₁ ≤ y₂) (z : ℤ × ℤ) :
    z ∈ (vertWalk u y₁ y₂ h).vertices ↔ z.1 = u ∧ y₁ ≤ z.2 ∧ z.2 ≤ y₂ := by
  simp only [vertWalk, TauCeti.ArrowWalk.vertices_castTarget, mem_vertices_vertWalkAux_iff]
  have hk : ((y₂ - y₁).toNat : ℤ) = y₂ - y₁ := Int.toNat_of_nonneg (Int.sub_nonneg.mpr h)
  omega

lemma vertices_vertWalk_succ (x y₁ y₂ : ℤ) (h : y₁ ≤ y₂) :
    (vertWalk x y₁ (y₂ + 1) (by omega)).vertices =
      (vertWalk x y₁ y₂ h).vertices ++ [(x, y₂ + 1)] := by
  have hk : (y₂ + 1 - y₁).toNat = (y₂ - y₁).toNat + 1 := by omega
  simp only [vertWalk, TauCeti.ArrowWalk.vertices_castTarget]
  have hcongr : ∀ k₁ k₂ (_ : k₁ = k₂),
      (vertWalkAux x y₁ k₁).vertices = (vertWalkAux x y₁ k₂).vertices := by rintro _ _ rfl; rfl
  rw [hcongr _ _ hk]
  simp only [vertWalkAux, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
  have : ((y₂ - y₁).toNat : ℤ) = y₂ - y₁ := Int.toNat_of_nonneg (Int.sub_nonneg.mpr h)
  rw [show y₁ + (((y₂ - y₁).toNat + 1 : ℕ) : ℤ) = y₂ + 1 by push_cast; omega]

/-- Constructs the unique lattice walk from `(x₀, 1)` to `(x₀ + L, yEnd)` whose `c`-th east step
(`0 ≤ c < L`) occurs at height `t c`. -/
def monoToWalkAux (x₀ : ℤ) :
    (L : ℕ) → (yEnd : ℤ) → 1 ≤ yEnd → (t : Fin L → ℤ) →
    (∀ c, 1 ≤ t c) → (∀ c, t c ≤ yEnd) → (∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) →
    TauCeti.ArrowWalk latticeDigraph.AdjHom (x₀, 1) (x₀ + L, yEnd)
  | 0, yEnd, hy, _, _, _, _ =>
    TauCeti.ArrowWalk.castTarget (show (x₀, yEnd) = (x₀ + (0 : ℕ), yEnd) by simp)
      (vertWalk x₀ 1 yEnd hy)
  | L + 1, yEnd, _, t, h1, h2, hm =>
    let yLast := t (Fin.last L)
    let p₀ := monoToWalkAux x₀ L yLast (h1 (Fin.last L)) (fun c : Fin L ↦ t c.castSucc)
      (fun c ↦ h1 c.castSucc) (fun c ↦ hm c.castSucc (Fin.last L) (Fin.le_last c.castSucc))
      (fun c₁ c₂ h ↦ hm c₁.castSucc c₂.castSucc (Fin.castSucc_le_castSucc_iff.mpr h))
    let p₂ := (p₀.comp (eastStep (x₀ + L) yLast)).comp
      (vertWalk (x₀ + L + 1) yLast yEnd (h2 (Fin.last L)))
    TauCeti.ArrowWalk.castTarget
      (Prod.ext (by push_cast; ring) rfl : (x₀ + L + 1, yEnd) = (x₀ + ((L + 1 : ℕ) : ℤ), yEnd))
      p₂

@[simp] private lemma monoToWalkAux_zero (x₀ yEnd : ℤ) (hy : 1 ≤ yEnd) (t : Fin 0 → ℤ)
    (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd) (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) :
    monoToWalkAux x₀ 0 yEnd hy t h1 h2 hm =
      TauCeti.ArrowWalk.castTarget (show (x₀, yEnd) = (x₀ + (0 : ℕ), yEnd) by simp)
        (vertWalk x₀ 1 yEnd hy) := rfl

@[simp] private lemma monoToWalkAux_succ (x₀ : ℤ) (L : ℕ) (yEnd : ℤ) (hy : 1 ≤ yEnd)
    (t : Fin (L + 1) → ℤ) (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd)
    (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) :
    monoToWalkAux x₀ (L + 1) yEnd hy t h1 h2 hm =
      TauCeti.ArrowWalk.castTarget
        (Prod.ext (by push_cast; ring) rfl : (x₀ + L + 1, yEnd) = (x₀ + ((L + 1 : ℕ) : ℤ), yEnd))
        (((monoToWalkAux x₀ L (t (Fin.last L)) (h1 (Fin.last L)) (fun c : Fin L ↦ t c.castSucc)
          (fun c ↦ h1 c.castSucc) (fun c ↦ hm c.castSucc (Fin.last L) (Fin.le_last c.castSucc))
          (fun c₁ c₂ h ↦ hm c₁.castSucc c₂.castSucc (Fin.castSucc_le_castSucc_iff.mpr h))).comp
          (eastStep (x₀ + L) (t (Fin.last L)))).comp
          (vertWalk (x₀ + L + 1) (t (Fin.last L)) yEnd (h2 (Fin.last L)))) := rfl

lemma vertices_monoToWalkAux_congr_length (x₀ : ℤ) {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (yEnd : ℤ) (hy : 1 ≤ yEnd) (t : Fin L₁ → ℤ)
    (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd) (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) :
    (monoToWalkAux x₀ L₁ yEnd hy t h1 h2 hm).vertices =
      (monoToWalkAux x₀ L₂ yEnd hy (fun c ↦ t (c.cast hL.symm))
        (fun _ ↦ h1 _) (fun _ ↦ h2 _) (fun _ _ h ↦ hm _ _ h)).vertices := by
  subst hL; rfl

lemma vertices_monoToWalkAux_succ_yEnd (x₀ : ℤ) (L : ℕ) (yEnd : ℤ) (hy : 1 ≤ yEnd)
    (t : Fin L → ℤ) (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd)
    (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) :
    (monoToWalkAux x₀ L (yEnd + 1) (by omega) t h1 (fun c ↦ (h2 c).trans (by omega)) hm).vertices =
      (monoToWalkAux x₀ L yEnd hy t h1 h2 hm).vertices ++ [(x₀ + L, yEnd + 1)] := by
  cases L with
  | zero =>
    simp only [monoToWalkAux_zero, TauCeti.ArrowWalk.vertices_castTarget, Nat.cast_zero, add_zero]
    exact vertices_vertWalk_succ x₀ 1 yEnd hy
  | succ L =>
    simp only [monoToWalkAux_succ, TauCeti.ArrowWalk.vertices_castTarget,
      TauCeti.ArrowWalk.vertices_comp, List.append_assoc]
    congr 1; rw [show x₀ + ((L + 1 : ℕ) : ℤ) = x₀ + (L : ℤ) + 1 by push_cast; ring]
    exact vertices_vertWalk_succ (x₀ + (L : ℤ) + 1) (t (Fin.last L)) yEnd (h2 (Fin.last L))

private lemma latticeWalkWeight_monoToWalkAux {R : Type*} [CommRing R] (x : ℤ → R)
    (x₀ : ℤ) (L : ℕ) (yEnd : ℤ) (hy : 1 ≤ yEnd) (t : Fin L → ℤ)
    (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd) (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) :
    latticeWalkWeight (jacobiTrudiWeight x) (monoToWalkAux x₀ L yEnd hy t h1 h2 hm) =
      ∏ c : Fin L, x (t c) := by
  induction L generalizing yEnd with
  | zero => simp [monoToWalkAux_zero, latticeWalkWeight_vertWalk]
  | succ L ih =>
    simp only [monoToWalkAux_succ, latticeWalkWeight_castTarget, latticeWalkWeight_comp,
      latticeWalkWeight_vertWalk, mul_one]
    rw [ih (t (Fin.last L)) (h1 (Fin.last L)) (fun c : Fin L ↦ t c.castSucc) _ _ _,
      Fin.prod_univ_castSucc]; simp [eastStep]

private lemma mem_vertices_comp_iff {u v w : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v)
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom v w) (z : ℤ × ℤ) :
    z ∈ (p.comp q).vertices ↔ z ∈ p.vertices ∨ z ∈ q.vertices := by
  constructor
  · intro hz; rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hz
    exact hz.elim (fun h ↦ .inl (List.mem_of_mem_dropLast h)) .inr
  · rintro (hp | hq)
    · obtain ⟨p₁, p₂, hpeq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices p hp
      rw [show TauCeti.ArrowWalk.comp p q = p₁.comp (p₂.comp q) by
          rw [hpeq]; exact Quiver.Path.comp_assoc p₁ p₂ q,
        TauCeti.ArrowWalk.vertices_comp, List.mem_append]
      exact .inr (Quiver.Path.start_mem_vertices (p₂.comp q))
    · rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]; exact .inr hq

lemma mem_vertices_monoToWalkAux_iff (x₀ : ℤ) (L : ℕ) (yEnd : ℤ) (hy : 1 ≤ yEnd)
    (t : Fin L → ℤ) (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd)
    (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) (z : ℤ × ℤ) :
    z ∈ (monoToWalkAux x₀ L yEnd hy t h1 h2 hm).vertices ↔
      ∃ (c : ℕ) (hc : c ≤ L), z.1 = x₀ + c ∧
        (if hc0 : 0 < c then t ⟨c - 1, by omega⟩ else 1) ≤ z.2 ∧
        z.2 ≤ (if hcL : c < L then t ⟨c, hcL⟩ else yEnd) := by
  induction L generalizing yEnd with
  | zero =>
    simp only [monoToWalkAux_zero, TauCeti.ArrowWalk.vertices_castTarget, mem_vertices_vertWalk_iff]
    refine ⟨fun ⟨h1z, h2z, h3z⟩ ↦ ⟨0, le_rfl, by simpa using h1z, by simpa using h2z,
      by simpa using h3z⟩, fun ⟨c, hc, h1z, h2z, h3z⟩ ↦ ?_⟩
    obtain rfl : c = 0 := Nat.le_zero.mp hc
    exact ⟨by simpa using h1z, by simpa using h2z, by simpa using h3z⟩
  | succ L ih =>
    rw [monoToWalkAux_succ, TauCeti.ArrowWalk.vertices_castTarget, mem_vertices_comp_iff,
      mem_vertices_comp_iff, ih, mem_vertices_vertWalk_iff]
    constructor
    · rintro ((⟨c, hc, hcx, hcy1, hcy2⟩ | heast) | ⟨hvx, hvy1, hvy2⟩)
      · refine ⟨c, by omega, hcx, hcy1, ?_⟩
        by_cases hcL : c < L
        · rw [dite_eq_left hcL] at hcy2; rw [dite_eq_left (by omega : c < L + 1)]; exact hcy2
        · obtain rfl : c = L := by omega
          rw [dite_eq_right (lt_irrefl c)] at hcy2
          rw [dite_eq_left (Nat.lt_succ_self c)]; exact hcy2
      · simp only [eastStep, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
          List.concat_eq_append, List.mem_append, List.mem_singleton] at heast
        rcases heast with rfl | rfl
        · refine ⟨L, Nat.le_succ L, rfl, ?_, ?_⟩
          · split_ifs with hL0
            · exact hm _ _ (Fin.mk_le_mk.mpr (by omega))
            · exact h1 (Fin.last L)
          · rw [dite_eq_left (Nat.lt_succ_self L)]; exact le_rfl
        · refine ⟨L + 1, le_rfl, by push_cast; ring, ?_, ?_⟩
          · rw [dite_eq_left (by omega : 0 < L + 1)]; exact le_rfl
          · rw [dite_eq_right (lt_irrefl (L + 1))]; exact h2 (Fin.last L)
      · exact ⟨L + 1, le_rfl, by push_cast at hvx ⊢; omega,
          by rw [dite_eq_left (by omega : 0 < L + 1)]; exact hvy1,
          by rw [dite_eq_right (lt_irrefl (L + 1))]; exact hvy2⟩
    · rintro ⟨c, hc, hcx, hcy1, hcy2⟩
      by_cases hcL : c < L + 1
      · left; left; refine ⟨c, by omega, hcx, hcy1, ?_⟩
        by_cases hcL' : c < L
        · rw [dite_eq_left hcL']; rw [dite_eq_left hcL] at hcy2; exact hcy2
        · obtain rfl : c = L := by omega
          rw [dite_eq_right (lt_irrefl c)]; rw [dite_eq_left hcL] at hcy2; exact hcy2
      · obtain rfl : c = L + 1 := by omega
        right; rw [dite_eq_left (by omega : 0 < L + 1)] at hcy1
        rw [dite_eq_right (lt_irrefl (L + 1))] at hcy2
        exact ⟨by push_cast at hcx ⊢; omega, hcy1, hcy2⟩

/-- Extracts the sequence of east-step heights from any directed lattice walk starting at
`(x₀, 1)`. -/
def walkToMonoAux (x₀ : ℤ) :
    {z : ℤ × ℤ} → TauCeti.ArrowWalk latticeDigraph.AdjHom (x₀, 1) z →
    Fin (z.1 - x₀).toNat → ℤ
  | _, Quiver.Path.nil => fun c ↦ (Fin.elim0 : Fin 0 → ℤ) (c.cast (by simp))
  | z, @Quiver.Path.cons _ _ _ mid _ q e =>
    fun c ↦
      if hhoriz : z.1 = mid.1 + 1 then
        have hlen : (z.1 - x₀).toNat = (mid.1 - x₀).toNat + 1 := by
          have := (fst_le_and_snd_le_of_latticeWalk q).1; dsimp at this; omega
        @Fin.snoc (mid.1 - x₀).toNat (fun _ ↦ ℤ) (walkToMonoAux x₀ q) z.2 (c.cast hlen)
      else
        have hlen : (z.1 - x₀).toNat = (mid.1 - x₀).toNat := by
          rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hhoriz h1).elim
          · rw [h1]
        walkToMonoAux x₀ q (c.cast hlen)

@[simp] private lemma walkToMonoAux_cons (x₀ : ℤ) {mid z : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom (x₀, 1) mid)
    (e : latticeDigraph.AdjHom mid z) (c : Fin (z.1 - x₀).toNat) :
    walkToMonoAux x₀ (Quiver.Path.cons q e) c =
      if hhoriz : z.1 = mid.1 + 1 then
        @Fin.snoc (mid.1 - x₀).toNat (fun _ ↦ ℤ) (walkToMonoAux x₀ q) z.2
          (c.cast (by have h1 : x₀ ≤ mid.1 := (fst_le_and_snd_le_of_latticeWalk q).1; omega))
      else
        walkToMonoAux x₀ q (c.cast (by
          rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hhoriz h1).elim
          · rw [h1])) := rfl

lemma walkToMonoAux_spec (x₀ : ℤ) {z : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom (x₀, 1) z) :
    (∀ c, 1 ≤ walkToMonoAux x₀ p c) ∧
      (∀ c, walkToMonoAux x₀ p c ≤ z.2) ∧
      (∀ c₁ c₂, c₁ ≤ c₂ → walkToMonoAux x₀ p c₁ ≤ walkToMonoAux x₀ p c₂) := by
  induction p with
  | nil =>
    have h0 : ((x₀, (1 : ℤ)).1 - x₀).toNat = 0 := by simp
    exact ⟨fun c ↦ (c.cast h0).elim0, fun c ↦ (c.cast h0).elim0, fun c ↦ (c.cast h0).elim0⟩
  | @cons mid z q e ih =>
    obtain ⟨ih1, ih2, ihm⟩ := ih
    by_cases hhoriz : z.1 = mid.1 + 1
    · rcases (latticeDigraph_adj _ _).mp e.down with ⟨_, hy⟩ | ⟨hx, _⟩
      · have hlen : (z.1 - x₀).toNat = (mid.1 - x₀).toNat + 1 := by
          have := (fst_le_and_snd_le_of_latticeWalk q).1; dsimp at this; omega
        refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c₁ c₂ hle ↦ ?_⟩
        · rw [walkToMonoAux_cons, dite_eq_left hhoriz]
          refine Fin.lastCases ?_ (fun i ↦ ?_) (c.cast hlen)
          · rw [Fin.snoc_last, hy]; exact (fst_le_and_snd_le_of_latticeWalk q).2
          · rw [Fin.snoc_castSucc]; exact ih1 i
        · rw [walkToMonoAux_cons, dite_eq_left hhoriz]
          refine Fin.lastCases ?_ (fun i ↦ ?_) (c.cast hlen)
          · rw [Fin.snoc_last]
          · rw [Fin.snoc_castSucc, hy]; exact ih2 i
        · rw [walkToMonoAux_cons, walkToMonoAux_cons, dite_eq_left hhoriz, dite_eq_left hhoriz]
          have hsnoc_mono : ∀ a b : Fin ((mid.1 - x₀).toNat + 1), a ≤ b →
              @Fin.snoc (mid.1 - x₀).toNat (fun _ ↦ ℤ) (walkToMonoAux x₀ q) z.2 a ≤
              @Fin.snoc (mid.1 - x₀).toNat (fun _ ↦ ℤ) (walkToMonoAux x₀ q) z.2 b := by
            intro a b hab; revert hab
            refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ ↦ ?_) b
            · rw [Fin.snoc_last]
              refine Fin.lastCases (by rw [Fin.snoc_last]) (fun i₁ ↦ ?_) a
              rw [Fin.snoc_castSucc, hy]; exact ih2 i₁
            · refine Fin.lastCases (fun h ↦ absurd h (not_le.mpr (Fin.castSucc_lt_last i₂)))
                (fun i₁ h ↦ ?_) a
              simp only [Fin.snoc_castSucc]; exact ihm i₁ i₂ (Fin.castSucc_le_castSucc_iff.mpr h)
          exact hsnoc_mono (c₁.cast hlen) (c₂.cast hlen) hle
      · omega
    · rcases (latticeDigraph_adj _ _).mp e.down with ⟨hx, _⟩ | ⟨hx, hy⟩
      · exact (hhoriz hx).elim
      · have hlen : (z.1 - x₀).toNat = (mid.1 - x₀).toNat := by rw [hx]
        refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c₁ c₂ h ↦ ?_⟩
        · rw [walkToMonoAux_cons, dite_eq_right hhoriz]; exact ih1 (c.cast hlen)
        · rw [walkToMonoAux_cons, dite_eq_right hhoriz]; exact (ih2 (c.cast hlen)).trans (by omega)
        · rw [walkToMonoAux_cons, walkToMonoAux_cons, dite_eq_right hhoriz, dite_eq_right hhoriz]
          exact ihm (c₁.cast hlen) (c₂.cast hlen) h

lemma walkToMonoAux_castTarget (x₀ : ℤ) {z₁ z₂ : ℤ × ℤ} (h : z₁ = z₂)
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom (x₀, 1) z₁) (c : Fin (z₂.1 - x₀).toNat) :
    walkToMonoAux x₀ (TauCeti.ArrowWalk.castTarget h p) c =
      walkToMonoAux x₀ p (c.cast (by rw [h])) := by
  subst h; rfl

lemma walkToMonoAux_comp_vertWalkAux (x₀ u y₁ : ℤ) (k : ℕ)
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom (x₀, 1) (u, y₁))
    (c : Fin ((u, y₁ + (k : ℤ)).1 - x₀).toNat) :
    walkToMonoAux x₀ (p.comp (vertWalkAux u y₁ k)) c = walkToMonoAux x₀ p c := by
  induction k with
  | zero =>
    simp only [vertWalkAux]
    have hcomp : p.comp (TauCeti.ArrowWalk.castTarget (show (u, y₁) = (u, y₁ + (0 : ℕ)) by simp)
        (TauCeti.ArrowWalk.nil (u, y₁))) =
        TauCeti.ArrowWalk.castTarget (show (u, y₁) = (u, y₁ + (0 : ℕ)) by simp) p :=
      TauCeti.ArrowWalk.vertices_injective (by simp)
    rw [hcomp, walkToMonoAux_castTarget]; rfl
  | succ k ih =>
    simp only [vertWalkAux, Quiver.Path.comp_cons]
    rw [walkToMonoAux_cons, dite_eq_right (by dsimp; omega)]; exact ih _

lemma walkToMonoAux_monoToWalkAux (x₀ : ℤ) (L : ℕ) (yEnd : ℤ) (hy : 1 ≤ yEnd)
    (t : Fin L → ℤ) (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd)
    (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) (c : Fin L) :
    walkToMonoAux x₀ (monoToWalkAux x₀ L yEnd hy t h1 h2 hm) (c.cast (by dsimp; omega)) = t c := by
  induction L generalizing yEnd with
  | zero => exact c.elim0
  | succ L ih =>
    rw [monoToWalkAux_succ, walkToMonoAux_castTarget]
    dsimp only [vertWalk]
    have hcomp_cast : ∀ {a b c' d : ℤ × ℤ} (h : c' = d)
        (p₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
        (p₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom b c'),
        p₁.comp (TauCeti.ArrowWalk.castTarget h p₂) =
          TauCeti.ArrowWalk.castTarget h (p₁.comp p₂) := by
      rintro a b c' _ rfl p₁ p₂; rfl
    rw [hcomp_cast, walkToMonoAux_castTarget, walkToMonoAux_comp_vertWalkAux]
    simp only [eastStep, Quiver.Path.comp_cons, Quiver.Path.comp_nil]
    rw [walkToMonoAux_cons, dite_eq_left rfl]
    simp only [Fin.cast_cast]
    refine Fin.lastCases ?_ (fun i ↦ ?_) c
    · rw [show Fin.cast (by dsimp; omega) (Fin.last L) =
          Fin.last ((x₀ + (L : ℤ), t (Fin.last L)).1 - x₀).toNat from Fin.ext (by dsimp; omega),
        Fin.snoc_last]
    · simp only [Fin.cast_castSucc, Fin.snoc_castSucc]
      exact ih (t (Fin.last L)) (h1 (Fin.last L)) (fun j : Fin L ↦ t j.castSucc)
        (fun j ↦ h1 j.castSucc) (fun j ↦ hm j.castSucc (Fin.last L) (Fin.le_last j.castSucc))
        (fun j₁ j₂ h ↦ hm j₁.castSucc j₂.castSucc (Fin.castSucc_le_castSucc_iff.mpr h)) i

private lemma vertices_vertWalk_self (x y : ℤ) : (vertWalk x y y le_rfl).vertices = [(x, y)] := by
  have h0 : (y - y).toNat = 0 := by simp
  simp only [vertWalk, TauCeti.ArrowWalk.vertices_castTarget]
  have hcongr : ∀ k (_ : k = 0), (vertWalkAux x y k).vertices = [(x, y)] := by
    rintro _ rfl; simp [vertWalkAux]
  exact hcongr _ h0

lemma vertices_monoToWalkAux_walkToMonoAux (x₀ : ℤ) {z : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom (x₀, 1) z) :
    (monoToWalkAux x₀ (z.1 - x₀).toNat z.2 (fst_le_and_snd_le_of_latticeWalk p).2
      (walkToMonoAux x₀ p) (walkToMonoAux_spec x₀ p).1
      (walkToMonoAux_spec x₀ p).2.1 (walkToMonoAux_spec x₀ p).2.2).vertices = p.vertices := by
  induction p with
  | nil =>
    rw [vertices_monoToWalkAux_congr_length x₀ (by simp : ((x₀, (1 : ℤ)).1 - x₀).toNat = 0),
      monoToWalkAux_zero, TauCeti.ArrowWalk.vertices_castTarget, TauCeti.ArrowWalk.vertices_nil]
    exact vertices_vertWalk_self x₀ 1
  | @cons mid z q e ih =>
    rcases (latticeDigraph_adj _ _).mp e.down with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hlen : (z.1 - x₀).toNat = (mid.1 - x₀).toNat + 1 := by
        have := (fst_le_and_snd_le_of_latticeWalk q).1; dsimp at this; omega
      rw [vertices_monoToWalkAux_congr_length x₀ hlen, monoToWalkAux_succ,
        TauCeti.ArrowWalk.vertices_castTarget, TauCeti.ArrowWalk.vertices_comp,
        TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_cons]
      have hlast : walkToMonoAux x₀ (q.cons e)
          ((Fin.last (mid.1 - x₀).toNat).cast hlen.symm) = z.2 := by
        rw [walkToMonoAux_cons, dite_eq_left hx]; simp
      have hinit : (fun c : Fin (mid.1 - x₀).toNat ↦
          walkToMonoAux x₀ (q.cons e) (c.castSucc.cast hlen.symm)) = walkToMonoAux x₀ q := by
        ext c; rw [walkToMonoAux_cons, dite_eq_left hx]; simp
      have hcongr_v : ∀ y' (_ : y' = z.2) h',
          (vertWalk (x₀ + ((mid.1 - x₀).toNat : ℤ) + 1) y' z.2 h').vertices =
            [(x₀ + ((mid.1 - x₀).toNat : ℤ) + 1, z.2)] := by
        rintro _ rfl _; exact vertices_vertWalk_self _ _
      have hmid_x := (fst_le_and_snd_le_of_latticeWalk q).1; dsimp at hmid_x
      have hp0_eq : ∀ a0 a1 a2 am, (monoToWalkAux x₀ (mid.1 - x₀).toNat
          (walkToMonoAux x₀ (q.cons e) ((Fin.last (mid.1 - x₀).toNat).cast hlen.symm))
          a0 (fun c : Fin (mid.1 - x₀).toNat ↦
              walkToMonoAux x₀ (q.cons e) (c.castSucc.cast hlen.symm)) a1 a2 am).vertices =
          q.vertices := fun a0 a1 a2 am ↦ by
        have : ∀ (y' : ℤ) (_ : y' = mid.2) (h1' : 1 ≤ y')
            (t' : Fin (mid.1 - x₀).toNat → ℤ) (_ : t' = walkToMonoAux x₀ q) (b1 b2 bm),
            (monoToWalkAux x₀ (mid.1 - x₀).toNat y' h1' t' b1 b2 bm).vertices = q.vertices := by
          rintro _ rfl _ _ rfl _ _ _; exact ih
        exact this _ (hlast.trans hy) a0 _ hinit a1 a2 am
      have heast_v : (eastStep (x₀ + ((mid.1 - x₀).toNat : ℤ))
          (walkToMonoAux x₀ (q.cons e) ((Fin.last (mid.1 - x₀).toNat).cast hlen.symm))).vertices =
          [mid, z] := by
        simp only [eastStep, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
          List.concat_eq_append, List.singleton_append]
        rw [show (x₀ + ((mid.1 - x₀).toNat : ℤ), walkToMonoAux x₀ (q.cons e)
            ((Fin.last (mid.1 - x₀).toNat).cast hlen.symm)) = mid from
            Prod.ext (by omega) (hlast.trans hy),
          show (x₀ + ((mid.1 - x₀).toNat : ℤ) + 1, walkToMonoAux x₀ (q.cons e)
            ((Fin.last (mid.1 - x₀).toNat).cast hlen.symm)) = z from
            Prod.ext (by omega) hlast]
      rw [hp0_eq, hcongr_v _ hlast _, heast_v]
      simp only [List.dropLast_append_of_ne_nil (by simp : [mid, z] ≠ []),
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil z []), List.dropLast_singleton,
        List.concat_eq_append]
      have hq_ne : q.vertices ≠ [] := List.ne_nil_of_mem (Quiver.Path.end_mem_vertices q)
      have hq_last : q.vertices.getLast hq_ne = mid :=
        Option.some.inj ((List.getLast?_eq_some_getLast hq_ne).symm.trans
          (TauCeti.ArrowWalk.vertices_getLast? q))
      rw [show q.vertices.dropLast ++ mid :: [] ++ [(x₀ + ↑(mid.1 - x₀).toNat + 1, z.2)] =
          (q.vertices.dropLast ++ [q.vertices.getLast hq_ne]) ++ [z] by
          rw [hq_last, show (x₀ + ((mid.1 - x₀).toNat : ℤ) + 1, z.2) = z from
            Prod.ext (by omega) rfl],
        List.dropLast_append_getLast]
    · have hlen : (z.1 - x₀).toNat = (mid.1 - x₀).toNat := by rw [hx]
      rw [vertices_monoToWalkAux_congr_length x₀ hlen]
      have hcongr : ∀ (y' : ℤ) (_ : y' = mid.2 + 1) (h1' : 1 ≤ y')
          (t' : Fin (mid.1 - x₀).toNat → ℤ) (_ : t' = walkToMonoAux x₀ q) (a1 a2 am),
          (monoToWalkAux x₀ (mid.1 - x₀).toNat y' h1' t' a1 a2 am).vertices =
            (monoToWalkAux x₀ (mid.1 - x₀).toNat mid.2
              (fst_le_and_snd_le_of_latticeWalk q).2 (walkToMonoAux x₀ q)
              (walkToMonoAux_spec x₀ q).1 (walkToMonoAux_spec x₀ q).2.1
              (walkToMonoAux_spec x₀ q).2.2).vertices ++
              [(x₀ + ((mid.1 - x₀).toNat : ℤ), mid.2 + 1)] := by
        rintro _ rfl _ _ rfl _ _ _
        exact vertices_monoToWalkAux_succ_yEnd x₀ (mid.1 - x₀).toNat mid.2 _ _ _ _ _
      have ht_eq : (fun c : Fin (mid.1 - x₀).toNat ↦
          walkToMonoAux x₀ (q.cons e) (c.cast hlen.symm)) = walkToMonoAux x₀ q := by
        ext c; rw [walkToMonoAux_cons, dite_eq_right (by omega)]; rfl
      rw [hcongr z.2 hy _ _ ht_eq _ _ _, ih, TauCeti.ArrowWalk.vertices_cons,
        List.concat_eq_append]
      congr 2; have hmid_x := (fst_le_and_snd_le_of_latticeWalk q).1; dsimp at hmid_x
      exact Prod.ext (by omega) hy.symm

/-- Non-intersecting path tuples (`σ = 1`) from `jtSource` to `jtTarget n μ` inside `jtBox n μ`. -/
abbrev JTNonIntersecting (n : ℕ) (μ : YoungDiagram) :=
  {P : TauCeti.PathTuple
    (latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom
    (fun i ↦ ⟨jtSource i, jtSource_mem_jtBox μ i⟩)
    (fun j ↦ ⟨jtTarget n μ j, jtTarget_mem_jtBox μ j⟩) 1 //
    TauCeti.IsNonIntersecting P}

lemma areVertexDisjoint_jtBox_symm {n : ℕ} (μ : YoungDiagram)
    {u₁ v₁ u₂ v₂ : ℤ × ℤ} (hu₁ : u₁ ∈ jtBox n μ) (hv₁ : v₁ ∈ jtBox n μ)
    (hu₂ : u₂ ∈ jtBox n μ) (hv₂ : v₂ ∈ jtBox n μ)
    {p : TauCeti.ArrowWalk (latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom
      ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩}
    {q : TauCeti.ArrowWalk (latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom
      ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩}
    (h : TauCeti.AreVertexDisjoint p q) :
    TauCeti.AreVertexDisjoint
      ((jtBoxWalkEquiv μ hu₁ hv₁).symm p) ((jtBoxWalkEquiv μ hu₂ hv₂).symm q) := by
  refine (areVertexDisjoint_latticeWalkEquivBox_iff (1, 1)
    ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ)) hu₁ hv₁ hu₂ hv₂ _ _).mp ?_
  change TauCeti.AreVertexDisjoint
    (jtBoxWalkEquiv μ hu₁ hv₁ ((jtBoxWalkEquiv μ hu₁ hv₁).symm p))
    (jtBoxWalkEquiv μ hu₂ hv₂ ((jtBoxWalkEquiv μ hu₂ hv₂).symm q))
  rw [Equiv.apply_symm_apply _ p, Equiv.apply_symm_apply _ q]; exact h

/-- Forward map from non-intersecting Jacobi–Trudi path tuples (`σ = 1`) to
`TauCeti.BoundedSSYT n μ`, mapping path `k` (`0 ≤ k < n`) to row `r = n - 1 - k` of the
tableau via its horizontal-step heights `y - 1`. -/
def jtPathTupleToBoundedSSYT {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (P : JTNonIntersecting n μ) : TauCeti.BoundedSSYT n μ := by
  let p : ∀ k : Fin n, TauCeti.ArrowWalk latticeDigraph.AdjHom (jtSource k) (jtTarget n μ k) :=
    fun k ↦ (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)).symm (P.1 k)
  let y : ∀ k : Fin n, Fin (μ.rowLen (n - 1 - (k : ℕ))) → ℤ := fun k c ↦
    walkToMonoAux ((k : ℤ) + 1) (p k) (c.cast (by dsimp [jtTarget]; omega))
  have hy_spec : ∀ k c, 1 ≤ y k c ∧ y k c ≤ n := fun k c ↦
    ⟨(walkToMonoAux_spec _ (p k)).1 _, (walkToMonoAux_spec _ (p k)).2.1 _⟩
  have hy_mono : ∀ k c₁ c₂, c₁ ≤ c₂ → y k c₁ ≤ y k c₂ := fun k c₁ c₂ h ↦
    (walkToMonoAux_spec _ (p k)).2.2 _ _ h
  have hp_eq : ∀ k : Fin n,
      (p k).vertices = (monoToWalkAux ((k : ℤ) + 1) (μ.rowLen (n - 1 - (k : ℕ))) (n : ℤ)
        (by have := k.isLt; omega) (y k)
        (fun c ↦ (hy_spec k c).1) (fun c ↦ (hy_spec k c).2) (hy_mono k)).vertices := fun k ↦ by
    have hlen : ((jtTarget n μ k).1 - ((k : ℤ) + 1)).toNat = μ.rowLen (n - 1 - (k : ℕ)) := by
      dsimp [jtTarget]; omega
    exact (vertices_monoToWalkAux_walkToMonoAux ((k : ℤ) + 1) (p k)).symm.trans
      (vertices_monoToWalkAux_congr_length ((k : ℤ) + 1) hlen _ _ _ _ _ _)
  let rowPath (r : ℕ) (hr : r < n) : Fin n := ⟨n - 1 - r, by omega⟩
  have hrowPath : ∀ (r : ℕ) (hr : r < n), n - 1 - (rowPath r hr : ℕ) = r := fun r hr ↦ by
    dsimp [rowPath]; omega
  let rowEntry (r c : ℕ) (hr : r < n) (hc : c < μ.rowLen r) : ℤ :=
    y (rowPath r hr) ⟨c, (hrowPath r hr).symm ▸ hc⟩
  have hy_step : ∀ (r c : ℕ) (hr : r + 1 < n) (hc : c < μ.rowLen (r + 1)),
      rowEntry r c (by omega)
        (lt_of_lt_of_le hc (μ.rowLen_anti r (r + 1) (Nat.le_succ r))) <
        rowEntry (r + 1) c hr hc := fun r c hr hc ↦ by
    let k := rowPath r (by omega); let k' := rowPath (r + 1) hr
    have hk_row : n - 1 - (k : ℕ) = r := hrowPath r (by omega)
    have hkk' : (k : ℤ) = (k' : ℤ) + 1 := by dsimp [k, k', rowPath]; omega
    have hdisj : TauCeti.AreVertexDisjoint (p k) (p k') :=
      areVertexDisjoint_jtBox_symm μ _ _ _ _ (P.2 (show k ≠ k' by
        intro h; have := congrArg Fin.val h; dsimp [k, k', rowPath] at this; omega))
    have hstep_k : ∀ (j : ℕ) (hj : j < μ.rowLen (r + 1)),
        y k ⟨j, (hrowPath r (by omega)).symm ▸
          lt_of_lt_of_le hj (μ.rowLen_anti r (r + 1) (Nat.le_succ r))⟩ <
        y k' ⟨j, (hrowPath (r + 1) hr).symm ▸ hj⟩ := fun j hj ↦ by
      induction j with
      | zero =>
        by_contra hle; push Not at hle
        have hrow_pos : 0 < μ.rowLen (n - 1 - (k : ℕ)) := by
          rw [hk_row]; exact lt_of_lt_of_le hj (μ.rowLen_anti r (r + 1) (Nat.le_succ r))
        have hmem_k :
            ((k : ℤ) + 1, y k' ⟨0, (hrowPath (r + 1) hr).symm ▸ hj⟩) ∈ (p k).vertices := by
          rw [hp_eq k]
          refine (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mpr
            ⟨0, Nat.zero_le _, by simp, ?_, ?_⟩
          · rw [dite_eq_right (lt_irrefl 0)]; exact (hy_spec k' _).1
          · rw [dite_eq_left hrow_pos]; exact hle
        have hmem_k' : ((k : ℤ) + 1, y k' ⟨0, (hrowPath (r + 1) hr).symm ▸ hj⟩) ∈
            (p k').vertices := by
          rw [hp_eq k']
          refine (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mpr
            ⟨1, (hrowPath (r + 1) hr).symm ▸ hj, by dsimp; omega,
              by rw [dite_eq_left Nat.zero_lt_one], ?_⟩
          split_ifs
          · exact hy_mono k' _ _ (Fin.mk_le_mk.mpr (Nat.zero_le 1))
          · exact (hy_spec k' _).2
        exact TauCeti.areVertexDisjoint_iff.mp hdisj _ hmem_k hmem_k'
      | succ j ihj =>
        have ih_prev := ihj (Nat.lt_of_succ_lt hj)
        by_contra hle; push Not at hle
        have hj_r : j + 1 < μ.rowLen (n - 1 - (k : ℕ)) :=
          (hrowPath r (by omega)).symm ▸
            lt_of_lt_of_le hj (μ.rowLen_anti r (r + 1) (Nat.le_succ r))
        have hj_r1 : j + 1 < μ.rowLen (n - 1 - (k' : ℕ)) := (hrowPath (r + 1) hr).symm ▸ hj
        have hmem_k : ((k : ℤ) + 1 + (j + 1 : ℕ), y k' ⟨j + 1, hj_r1⟩) ∈ (p k).vertices := by
          rw [hp_eq k]
          refine (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mpr
            ⟨j + 1, le_of_lt hj_r, rfl, ?_, by rw [dite_eq_left hj_r]; exact hle⟩
          rw [dite_eq_left (Nat.succ_pos j)]
          exact le_of_lt
            (lt_of_lt_of_le ih_prev (hy_mono k' _ _ (Fin.mk_le_mk.mpr (Nat.le_succ j))))
        have hmem_k' : ((k : ℤ) + 1 + (j + 1 : ℕ), y k' ⟨j + 1, hj_r1⟩) ∈ (p k').vertices := by
          rw [hp_eq k']
          refine (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mpr
            ⟨j + 2, hj_r1, by dsimp; omega, ?_, ?_⟩
          · rw [dite_eq_left (by omega : 0 < j + 2)]
            exact le_of_eq (congrArg (y k') (Fin.ext (by dsimp only; omega)))
          · split_ifs
            · exact hy_mono k' _ _ (Fin.mk_le_mk.mpr (Nat.le_succ (j + 1)))
            · exact (hy_spec k' _).2
        exact TauCeti.areVertexDisjoint_iff.mp hdisj _ hmem_k hmem_k'
    exact hstep_k c hc
  let entry : ℕ → ℕ → ℕ := fun r c ↦
    if hrc : r < n ∧ c < μ.rowLen r then (rowEntry r c hrc.1 hrc.2 - 1).toNat else 0
  have hentry_cast : ∀ {r c : ℕ} (hr : r < n) (hc : c < μ.rowLen r),
      (entry r c : ℤ) + 1 = rowEntry r c hr hc := fun {r c} hr hc ↦ by
    have hent : entry r c = (rowEntry r c hr hc - 1).toNat := dite_eq_left ⟨hr, hc⟩
    have h1 := (hy_spec (rowPath r hr) ⟨c, (hrowPath r hr).symm ▸ hc⟩).1
    rw [hent]; dsimp only [rowEntry] at h1 ⊢; omega
  refine ⟨⟨entry, ?_, ?_, ?_⟩, ?_⟩
  · intro r c₁ c₂ hle hmem
    have hc₂ : c₂ < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hr : r < n := lt_of_lt_of_le (YoungDiagram.lt_colLen_zero_of_mem hmem) hμ
    have hc₁ : c₁ < μ.rowLen r := lt_of_le_of_lt (Nat.le_of_lt hle) hc₂
    have := hentry_cast hr hc₁; have := hentry_cast hr hc₂
    have := hy_mono (rowPath r hr) ⟨c₁, (hrowPath r hr).symm ▸ hc₁⟩
      ⟨c₂, (hrowPath r hr).symm ▸ hc₂⟩ (Fin.mk_le_mk.mpr (Nat.le_of_lt hle))
    dsimp only [rowEntry] at *; omega
  · intro r₁ r₂ c hlt hmem
    have hentry_step : ∀ r, (r + 1, c) ∈ μ → entry r c < entry (r + 1) c := fun r hm ↦ by
      have hc : c < μ.rowLen (r + 1) := YoungDiagram.mem_iff_lt_rowLen.mp hm
      have hr1 : r + 1 < n := lt_of_lt_of_le (YoungDiagram.lt_colLen_zero_of_mem hm) hμ
      have hc0 : c < μ.rowLen r := lt_of_lt_of_le hc (μ.rowLen_anti r (r + 1) (Nat.le_succ r))
      have := hentry_cast (by omega) hc0; have := hentry_cast hr1 hc
      have := hy_step r c hr1 hc; omega
    induction r₂, hlt using Nat.le_induction with
    | base => exact hentry_step r₁ hmem
    | succ r₂ _ ih =>
      exact (ih (μ.up_left_mem (Nat.le_succ _) le_rfl hmem)).trans (hentry_step r₂ hmem)
  · intro r c hnot
    exact dite_eq_right
      fun h : r < n ∧ c < μ.rowLen r ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr h.2)
  · intro r c hmem; change entry r c < n
    have hc : c < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hr : r < n := lt_of_lt_of_le (YoungDiagram.lt_colLen_zero_of_mem hmem) hμ
    have := hentry_cast hr hc; have := (hy_spec (rowPath r hr) ⟨c, (hrowPath r hr).symm ▸ hc⟩).2
    dsimp only [rowEntry] at *; omega

lemma jtPathTupleToBoundedSSYT_apply {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (P : JTNonIntersecting n μ) (r c : ℕ) (hr : r < n) (hc : c < μ.rowLen r) :
    (jtPathTupleToBoundedSSYT hμ P).1 r c =
      (walkToMonoAux (((n - 1 - r : ℕ) : ℤ) + 1)
        ((jtBoxWalkEquiv μ (jtSource_mem_jtBox μ ⟨n - 1 - r, by omega⟩)
          (jtTarget_mem_jtBox μ ⟨n - 1 - r, by omega⟩)).symm
          (P.1 ⟨n - 1 - r, by omega⟩))
        (Fin.cast (by dsimp [jtTarget]; omega)
          ⟨c, (show n - 1 - (n - 1 - r) = r by omega).symm ▸ hc⟩) - 1).toNat :=
  dite_eq_left ⟨hr, hc⟩

lemma boundedSSYT_row_monotone {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ)
    (r : ℕ) (c₁ c₂ : Fin (μ.rowLen r)) (h : c₁ ≤ c₂) :
    (T.1 r c₁.1 : ℤ) + 1 ≤ (T.1 r c₂.1 : ℤ) + 1 := by
  have := T.1.row_weak_of_le (Fin.mk_le_mk.mp h) (YoungDiagram.mem_iff_lt_rowLen.mpr c₂.isLt)
  omega

/-- Lattice walk encoding row `n - 1 - k` of `T : TauCeti.BoundedSSYT n μ`. -/
def boundedSSYTRowWalk {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) (k : Fin n) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (jtSource k) (jtTarget n μ k) :=
  monoToWalkAux ((k : ℤ) + 1) (μ.rowLen (n - 1 - (k : ℕ))) (n : ℤ) (by have := k.isLt; omega)
    (fun c ↦ (T.1 (n - 1 - (k : ℕ)) c.1 : ℤ) + 1) (fun _ ↦ by omega)
    (fun c ↦ by have := T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt); omega)
    (boundedSSYT_row_monotone T (n - 1 - (k : ℕ)))

/-- Inverse map from `TauCeti.BoundedSSYT n μ` to non-intersecting Jacobi–Trudi path tuples
(`σ = 1`), sending row `r` of `T` to path `k = n - 1 - r` with `c`-th east step at height
`T r c + 1`. -/
def boundedSSYTToJtPathTuple {n : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT n μ) :
    JTNonIntersecting n μ := by
  let P_box : ∀ k : Fin n,
      TauCeti.ArrowWalk
        (latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom
        ⟨jtSource k, jtSource_mem_jtBox μ k⟩ ⟨jtTarget n μ k, jtTarget_mem_jtBox μ k⟩ :=
    fun k ↦ jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)
      (boundedSSYTRowWalk T k)
  refine ⟨P_box, fun k' k hne ↦ ?_⟩
  have hk_or := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  wlog hk'k : (k' : ℕ) < (k : ℕ) generalizing k' k
  · exact (this k k' hne.symm hk_or.symm (hk_or.resolve_left hk'k)).symm
  change TauCeti.AreVertexDisjoint (P_box k') (P_box k); dsimp only [P_box]
  rw [areVertexDisjoint_latticeWalkEquivBox_iff, TauCeti.areVertexDisjoint_iff]
  intro z hzk' hzk; dsimp only [boundedSSYTRowWalk] at hzk' hzk
  obtain ⟨c', hc', hcx', hcy'1, _⟩ := (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mp hzk'
  obtain ⟨c, hc, hcx, _, hcy2⟩ := (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mp hzk
  have hc'_pos : 0 < c' := by omega
  have hc_le_prev' : c ≤ c' - 1 := by omega
  have hprev'_lt : c' - 1 < μ.rowLen (n - 1 - (k' : ℕ)) := by omega
  have hrow_anti := μ.rowLen_anti (n - 1 - (k : ℕ)) (n - 1 - (k' : ℕ)) (by omega)
  have hc_lt_r : c < μ.rowLen (n - 1 - (k : ℕ)) := by omega
  have h1 : (T.1 (n - 1 - (k' : ℕ)) (c' - 1) : ℤ) + 1 ≤ z.2 := by
    rw [dite_eq_left hc'_pos] at hcy'1; exact hcy'1
  have h2 : z.2 ≤ (T.1 (n - 1 - (k : ℕ)) c : ℤ) + 1 := by
    rw [dite_eq_left hc_lt_r] at hcy2; exact hcy2
  have hmem_cell : (n - 1 - (k' : ℕ), c' - 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hprev'_lt
  have hrow_le := T.1.row_weak_of_le hc_le_prev' hmem_cell
  have hcol_lt := T.1.col_strict (show n - 1 - (k : ℕ) < n - 1 - (k' : ℕ) by omega)
    (μ.up_left_mem le_rfl hc_le_prev' hmem_cell)
  omega

private lemma boundedSSYTToJtPathTuple_apply {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT n μ) (k : Fin n) :
    (boundedSSYTToJtPathTuple T).1 k =
      jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)
        (boundedSSYTRowWalk T k) := rfl

/-- Explicit bijection between non-intersecting path tuples (`σ = 1`) in the Jacobi–Trudi
lattice network and `TauCeti.BoundedSSYT n μ`. -/
def jtNonIntersectingEquivBoundedSSYT {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    JTNonIntersecting n μ ≃ TauCeti.BoundedSSYT n μ where
  toFun := jtPathTupleToBoundedSSYT hμ
  invFun := boundedSSYTToJtPathTuple
  left_inv P := Subtype.ext <| funext fun k ↦ by
    apply (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)).symm.injective
    rw [boundedSSYTToJtPathTuple_apply, Equiv.symm_apply_apply]
    apply TauCeti.ArrowWalk.vertices_injective; dsimp only [boundedSSYTRowWalk]
    let pk := (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)).symm (P.1 k)
    have hlen : ((jtTarget n μ k).1 - ((k : ℤ) + 1)).toNat = μ.rowLen (n - 1 - (k : ℕ)) := by
      dsimp [jtTarget]; omega
    have hv' := (vertices_monoToWalkAux_walkToMonoAux ((k : ℤ) + 1) pk).symm.trans
      (vertices_monoToWalkAux_congr_length ((k : ℤ) + 1) hlen _ _ _ _ _ _)
    change (monoToWalkAux ((k : ℤ) + 1) (μ.rowLen (n - 1 - (k : ℕ))) (n : ℤ) _ _ _ _ _).vertices =
      pk.vertices
    rw [hv']
    have hmono_congr : ∀ {t₁ t₂ : Fin (μ.rowLen (n - 1 - (k : ℕ))) → ℤ} (_ : t₁ = t₂)
        (hy : 1 ≤ (n : ℤ)) (a1 a2 am b1 b2 bm),
        (monoToWalkAux ((k : ℤ) + 1) (μ.rowLen (n - 1 - (k : ℕ))) (n : ℤ) hy t₁ a1 a2 am).vertices =
          (monoToWalkAux ((k : ℤ) + 1) (μ.rowLen (n - 1 - (k : ℕ))) (n : ℤ)
            hy t₂ b1 b2 bm).vertices := by rintro _ _ rfl _ _ _ _ _ _ _; rfl
    refine hmono_congr (funext fun c ↦ ?_) _ _ _ _ _ _ _
    have hk : (k : ℕ) < n := k.isLt; have hr : n - 1 - (k : ℕ) < n := by omega
    have hfin : (⟨n - 1 - (n - 1 - (k : ℕ)), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    change ((jtPathTupleToBoundedSSYT hμ P).1 (n - 1 - (k : ℕ)) c.1 : ℤ) + 1 =
      walkToMonoAux ((k : ℤ) + 1) pk (c.cast hlen.symm)
    rw [jtPathTupleToBoundedSSYT_apply hμ P (n - 1 - (k : ℕ)) c.1 hr c.isLt]
    have h1 := (walkToMonoAux_spec ((k : ℤ) + 1) pk).1 (c.cast hlen.symm)
    have hcast_eq : ∀ (r' : Fin n) (_ : r' = k)
        (hc1 : c.1 < μ.rowLen (n - 1 - (r' : ℕ)))
        (h2' : μ.rowLen (n - 1 - (r' : ℕ)) = ((jtTarget n μ r').1 - ((r' : ℤ) + 1)).toNat),
        walkToMonoAux ((r' : ℤ) + 1)
          ((jtBoxWalkEquiv μ (jtSource_mem_jtBox μ r') (jtTarget_mem_jtBox μ r')).symm (P.1 r'))
          (Fin.cast h2' ⟨c.1, hc1⟩) = walkToMonoAux ((k : ℤ) + 1) pk (c.cast hlen.symm) := by
      rintro _ rfl _ _; rfl
    have heq := hcast_eq ⟨n - 1 - (n - 1 - (k : ℕ)), by omega⟩ hfin
      ((congrArg (fun m ↦ c.1 < μ.rowLen (n - 1 - m))
        (by dsimp; omega : (⟨n - 1 - (n - 1 - (k : ℕ)), by omega⟩ : Fin n).1 = k)).mpr c.isLt)
      (by dsimp [jtTarget]; omega)
    dsimp only at heq; rw [heq]; omega
  right_inv T := Subtype.ext <| _root_.SemistandardYoungTableau.ext fun r c ↦ by
    by_cases hrc : (r, c) ∈ μ
    · have hc : c < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hrc
      have hr : r < n := lt_of_lt_of_le (YoungDiagram.lt_colLen_zero_of_mem hrc) hμ
      let k : Fin n := ⟨n - 1 - r, by omega⟩
      have hidx : n - 1 - (k : ℕ) = r := by dsimp [k]; omega
      rw [jtPathTupleToBoundedSSYT_apply hμ (boundedSSYTToJtPathTuple T) r c hr hc]
      have hbox_eq : (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)).symm
          ((boundedSSYTToJtPathTuple T).1 k) = boundedSSYTRowWalk T k := by
        rw [boundedSSYTToJtPathTuple_apply]; exact Equiv.symm_apply_apply _ _
      have heq_p : walkToMonoAux (((n - 1 - r : ℕ) : ℤ) + 1)
          ((jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)).symm
            ((boundedSSYTToJtPathTuple T).1 k))
          (Fin.cast (by dsimp [jtTarget, k]; omega) ⟨c, hidx.symm ▸ hc⟩) =
          walkToMonoAux ((k : ℤ) + 1) (boundedSSYTRowWalk T k)
            (Fin.cast (by dsimp [jtTarget]; omega) ⟨c, hidx.symm ▸ hc⟩) := by rw [hbox_eq]
      change (walkToMonoAux (((n - 1 - r : ℕ) : ℤ) + 1)
          ((jtBoxWalkEquiv μ (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)).symm
            ((boundedSSYTToJtPathTuple T).1 k))
          (Fin.cast (by dsimp [jtTarget, k]; omega) ⟨c, hidx.symm ▸ hc⟩) - 1).toNat = T.1 r c
      rw [heq_p]; dsimp only [boundedSSYTRowWalk]
      rw [walkToMonoAux_monoToWalkAux ((k : ℤ) + 1) (μ.rowLen (n - 1 - (k : ℕ))) (n : ℤ)
        (by omega) _ _ _ _ ⟨c, hidx.symm ▸ hc⟩]
      simp only [hidx]; omega
    · rw [(jtPathTupleToBoundedSSYT hμ (boundedSSYTToJtPathTuple T)).1.zeros hrc, T.1.zeros hrc]

/-- The path-tuple weight of `boundedSSYTToJtPathTuple T` under `jacobiTrudiWeight x` equals
the tableau monomial `∏ i : Fin n, x (i + 1) ^ (BoundedSSYT.weight T i)`. -/
theorem pathTupleWeight_jacobiTrudiWeight_boundedSSYTToJtPathTuple {R : Type*} [CommRing R]
    (x : ℤ → R) {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (T : TauCeti.BoundedSSYT n μ) :
    TauCeti.pathTupleWeight
        (fun u v _ ↦ jacobiTrudiWeight x u.1 v.1) (boundedSSYTToJtPathTuple T).1 =
      ∏ i : Fin n, x ((i : ℤ) + 1) ^ (TauCeti.BoundedSSYT.weight T i) := by
  rw [TauCeti.pathTupleWeight_def]
  have hterm : ∀ k : Fin n,
      TauCeti.pathWeight (fun u v _ ↦ jacobiTrudiWeight x u.1 v.1)
        ((boundedSSYTToJtPathTuple T).1 k) =
      ∏ c : Fin (μ.rowLen (n - 1 - (k : ℕ))), x ((T.1 (n - 1 - (k : ℕ)) c.1 : ℤ) + 1) := fun k ↦ by
    rw [boundedSSYTToJtPathTuple_apply]
    have hpw' := pathWeight_latticeWalkEquivBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))
      (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k) (fun u v ↦ jacobiTrudiWeight x u v)
      (boundedSSYTRowWalk T k)
    change TauCeti.pathWeight (fun u v _ ↦ jacobiTrudiWeight x u.1 v.1)
      (latticeWalkEquivBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))
        (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k) (boundedSSYTRowWalk T k)) = _
    rw [hpw', ← latticeWalkWeight_def, boundedSSYTRowWalk, latticeWalkWeight_monoToWalkAux]
  simp_rw [hterm]; rw [← Equiv.prod_comp Fin.revPerm]
  have hrev : (∏ r : Fin n, ∏ c : Fin (μ.rowLen (n - 1 - (Fin.rev r : ℕ))),
        x ((T.1 (n - 1 - (Fin.rev r : ℕ)) c.1 : ℤ) + 1)) =
      ∏ cell ∈ μ.cells, x ((T.1 cell.1 cell.2 : ℤ) + 1) := by
    rw [YoungDiagram.prod_cells_eq_prod_range μ hμ, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hidx : n - 1 - (Fin.rev r : ℕ) = (r : ℕ) := by have := r.isLt; rw [Fin.val_rev]; omega
    rw [← Fin.prod_univ_eq_prod_range (fun c ↦ x ((T.1 (r : ℕ) c : ℤ) + 1))]
    revert hidx; generalize n - 1 - (Fin.rev r : ℕ) = r'; rintro rfl; rfl
  change (∏ r : Fin n, ∏ c : Fin (μ.rowLen (n - 1 - (Fin.rev r : ℕ))),
    x ((T.1 (n - 1 - (Fin.rev r : ℕ)) c.1 : ℤ) + 1)) = _
  rw [hrev]
  cases n with
  | zero =>
    have hempty : μ.cells = ∅ := Finset.eq_empty_of_forall_notMem fun c hm ↦
      by have := YoungDiagram.lt_colLen_zero_of_mem hm; omega
    rw [hempty]; simp
  | succ m =>
    let f : ℕ × ℕ → Fin (m + 1) := fun cell ↦
      if hcell : (cell.1, cell.2) ∈ μ then ⟨T.1 cell.1 cell.2, T.entry_lt hcell⟩ else 0
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfilt : (μ.cells.filter fun cell ↦ f cell = i) =
        μ.cells.filter fun cell ↦ T.1 cell.1 cell.2 = (i : ℕ) := by
      ext cell; simp only [Finset.mem_filter, YoungDiagram.mem_cells]
      refine and_congr_right fun hc ↦ ?_
      dsimp only [f]; rw [dite_eq_left hc, Fin.ext_iff]
    have hfib : (∏ cell ∈ μ.cells with f cell = i, x ((T.1 cell.1 cell.2 : ℤ) + 1)) =
        ∏ _cell ∈ μ.cells with f _cell = i, x ((i : ℤ) + 1) :=
      Finset.prod_congr rfl fun cell hc ↦ by
        simp only [Finset.mem_filter, hfilt, YoungDiagram.mem_cells] at hc
        rw [hc.2]
    rw [hfib, Finset.prod_const, hfilt, TauCeti.BoundedSSYT.weight_apply,
      SemistandardYoungTableau.content_apply]

/-- **Jacobi–Trudi identity**: for any Young diagram `μ` with at
most `n` rows (`μ.colLen 0 ≤ n`) and any `x : ℤ → R`, the `n`-variable Schur polynomial
`TauCeti.diagramSchurPoly n R μ` evaluated at `i ↦ x (i + 1)` equals the determinant of
`TauCeti.hsymmInt (Fin n) R (μ.rowLen i - i + j)`. -/
theorem aeval_diagramSchurPoly_eq_det_hsymmInt {R : Type*} [CommRing R] (x : ℤ → R)
    (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.aeval (fun i : Fin n ↦ x ((i : ℤ) + 1)) (TauCeti.diagramSchurPoly n R μ) =
      (Matrix.of fun i j : Fin n ↦
        MvPolynomial.aeval (fun k : Fin n ↦ x ((k : ℤ) + 1))
          (TauCeti.hsymmInt (Fin n) R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))).det := by
  classical
  rw [← det_latticePathWeightSum_jacobiTrudiWeight_eq_det_hsymmInt x n μ,
    det_latticePathWeightSum_eq_sum_nonIntersecting_id (jacobiTrudiWeight x)
      jtSource (jtTarget n μ) (jtSource_mem_jtBox μ) (jtTarget_mem_jtBox μ)
      (fun _ hσ P ↦ not_isNonIntersecting_jt_of_ne_one μ hσ P)]
  have hQ : @TauCeti.Quiver.IsAcyclic ↥(jtBox n μ : Set (ℤ × ℤ))
      ⟨(latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom⟩ :=
    Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph _ _)
  rw [← Finset.sum_coe_sort (TauCeti.nonIntersectingFinset hQ _ _ 1)]
  let e := (jtNonIntersectingEquivBoundedSSYT hμ).symm.trans
    (Equiv.subtypeEquivRight (fun _ ↦ (TauCeti.mem_nonIntersectingFinset hQ).symm))
  rw [← Equiv.sum_comp e (fun P ↦
    TauCeti.pathTupleWeight (fun u v _ ↦ jacobiTrudiWeight x u.1 v.1) P.1)]
  change MvPolynomial.eval (fun i : Fin n ↦ x ((i : ℤ) + 1)) (TauCeti.diagramSchurPoly n R μ) = _
  rw [TauCeti.eval_diagramSchurPoly]
  exact Finset.sum_congr rfl fun T _ ↦
    (pathTupleWeight_jacobiTrudiWeight_boundedSSYTToJtPathTuple x hμ T).symm

end TableauBijection

/-! ### Section 3 Step 1: Reduction of source vertices `a'_i = (i + 1, n - i)` -/

section StepOne

/-- Local quiver instance on `ℤ × ℤ` for Section 3 Step 1 reduction proofs. -/
local instance instQuiverLatticeStep1 : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩

/-- Shifted source vertices `a'_i = (i + 1, n - i)` (`0 ≤ i < n`) in Section 3 Step 1. -/
abbrev step1Source (n : ℕ) (i : Fin n) : ℤ × ℤ := ((i : ℤ) + 1, (n : ℤ) - (i : ℕ))

theorem step1Source_mem_jtBox {n : ℕ} (μ : YoungDiagram) (i : Fin n) :
    step1Source n i ∈ jtBox n μ := by
  rw [mem_latticeBox, step1Source]; have hi := i.isLt; omega

/-- Non-intersecting path tuples (`σ = 1`) from `step1Source n` to `jtTarget n μ` inside
`jtBox n μ`. -/
abbrev Step1NonIntersecting (n : ℕ) (μ : YoungDiagram) :=
  {P' : TauCeti.PathTuple
    (latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom
    (fun i ↦ ⟨step1Source n i, step1Source_mem_jtBox μ i⟩)
    (fun j ↦ ⟨jtTarget n μ j, jtTarget_mem_jtBox μ j⟩) 1 //
    TauCeti.IsNonIntersecting P'}

/-- Unboxed lattice walk for the `i`-th path of a Jacobi–Trudi non-intersecting tuple. -/
noncomputable abbrev jtUnboxWalk {n : ℕ} (μ : YoungDiagram) (P : JTNonIntersecting n μ)
    (i : Fin n) : TauCeti.ArrowWalk latticeDigraph.AdjHom (jtSource i) (jtTarget n μ i) :=
  (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ i) (jtTarget_mem_jtBox μ i)).symm (P.1 i)

/-- Unboxed lattice walk for the `i`-th path of a Step 1 non-intersecting tuple. -/
noncomputable abbrev step1UnboxWalk {n : ℕ} (μ : YoungDiagram) (P' : Step1NonIntersecting n μ)
    (i : Fin n) : TauCeti.ArrowWalk latticeDigraph.AdjHom (step1Source n i) (jtTarget n μ i) :=
  (jtBoxWalkEquiv μ (step1Source_mem_jtBox μ i) (jtTarget_mem_jtBox μ i)).symm (P'.1 i)

private lemma vertices_jtPathTuple_eq {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (P : JTNonIntersecting n μ) (i : Fin n) :
    (jtUnboxWalk μ P i).vertices =
      (boundedSSYTRowWalk (jtPathTupleToBoundedSSYT hμ P) i).vertices := by
  have hP := (jtNonIntersectingEquivBoundedSSYT hμ).symm_apply_apply P
  have hR : jtUnboxWalk μ (boundedSSYTToJtPathTuple (jtPathTupleToBoundedSSYT hμ P)) i =
      boundedSSYTRowWalk (jtPathTupleToBoundedSSYT hμ P) i := by
    dsimp only [jtUnboxWalk]
    rw [boundedSSYTToJtPathTuple_apply]; exact Equiv.symm_apply_apply _ _
  change (jtUnboxWalk μ P i).vertices = _
  rw [← hR]
  exact congrArg (fun R : JTNonIntersecting n μ ↦ (jtUnboxWalk μ R i).vertices) hP.symm

/-- In any non-intersecting path tuple from `jtSource` to `jtTarget n μ` (`σ = 1`), path `i` stays
strictly vertical at `u = i + 1` before reaching height `n - i`. -/
theorem fst_eq_of_mem_vertices_jt_of_snd_lt {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (P : JTNonIntersecting n μ) (i : Fin n) {z : ℤ × ℤ}
    (hz : z ∈ (jtUnboxWalk μ P i).vertices) (hv : z.2 < (n : ℤ) - (i : ℕ)) :
    z.1 = (i : ℤ) + 1 := by
  rw [vertices_jtPathTuple_eq hμ P i] at hz; dsimp only [boundedSSYTRowWalk] at hz
  obtain ⟨c, hc, hcx, hcy1, _⟩ := (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mp hz
  by_cases hc0 : c = 0
  · subst hc0; simpa using hcx
  · have hle_z2 : ((jtPathTupleToBoundedSSYT hμ P).1 (n - 1 - (i : ℕ)) (c - 1) : ℤ) + 1 ≤ z.2 := by
      rw [dite_eq_left (Nat.pos_of_ne_zero hc0)] at hcy1; exact hcy1
    have hi_lt : (i : ℕ) < n := i.isLt
    have hle := SemistandardYoungTableau.le_entry (jtPathTupleToBoundedSSYT hμ P).1
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : c - 1 < μ.rowLen (n - 1 - (i : ℕ))))
    have hcast : ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - (i : ℕ) - 1 := by omega
    omega

/-- In any non-intersecting path tuple from `jtSource` to `jtTarget n μ` (`σ = 1`), path `i`
passes through `step1Source n i = (i + 1, n - i)`. -/
theorem step1Source_mem_vertices_jt {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (P : JTNonIntersecting n μ) (i : Fin n) :
    step1Source n i ∈ (jtUnboxWalk μ P i).vertices := by
  rw [vertices_jtPathTuple_eq hμ P i]; dsimp only [boundedSSYTRowWalk]
  refine (mem_vertices_monoToWalkAux_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨0, Nat.zero_le _, by simp, by simp only [lt_irrefl, ↓reduceDIte]; have := i.isLt; omega, ?_⟩
  have hi_lt : (i : ℕ) < n := i.isLt
  split_ifs with h0
  · have hle := SemistandardYoungTableau.le_entry (jtPathTupleToBoundedSSYT hμ P).1
      (YoungDiagram.mem_iff_lt_rowLen.mpr h0)
    have hcast : ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - (i : ℕ) - 1 := by omega
    dsimp only [step1Source]; omega
  · dsimp only [step1Source]; omega

/-- Every vertex `(u, v)` visited by a lattice walk starting at `step1Source n i` satisfies
`u + v ≥ n + 1`. -/
theorem add_ge_of_mem_vertices_step1 {n : ℕ} (i : Fin n) {v_end : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom (step1Source n i) v_end)
    {z : ℤ × ℤ} (hz : z ∈ p.vertices) : (n : ℤ) + 1 ≤ z.1 + z.2 := by
  have h1 := (fst_le_of_mem_vertices_latticeWalk p hz).1
  have h2 := (snd_le_of_mem_vertices_latticeWalk p hz).1
  dsimp [step1Source] at h1 h2; omega

/-- When `x k = 0` for all `k ≥ n + 1`, `mainWeight x` and `jacobiTrudiWeight x` agree on every
directed lattice edge `(u, v)` with `u.1 + u.2 ≥ n + 1`. -/
theorem mainWeight_eq_jacobiTrudiWeight_of_add_ge {R : Type*} [Ring R] (x : ℤ → R) {n : ℕ}
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) {u v : ℤ × ℤ}
    (huv : (n : ℤ) + 1 ≤ u.1 + u.2) : mainWeight x u v = jacobiTrudiWeight x u v := by
  simp only [mainWeight_def, jacobiTrudiWeight_def]; split_ifs
  · rw [hx (u.1 + u.2) huv, sub_zero]
  · rfl

/-- Order-preservation for Step 1 source vertices `step1Source n`: if `σ ≠ 1`, no path tuple from
`step1Source n` to `jtTarget n μ ∘ σ` in `latticeBoxDigraph` is non-intersecting. -/
theorem not_isNonIntersecting_step1_of_ne_one {n : ℕ} (μ : YoungDiagram)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom
      (fun i ↦ ⟨step1Source n i, step1Source_mem_jtBox μ i⟩)
      (fun j ↦ ⟨jtTarget n μ j, jtTarget_mem_jtBox μ j⟩) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  intro hnon
  obtain ⟨i, j, hij, hσij⟩ := exists_inversion_of_ne_one hσ
  let p := (jtBoxWalkEquiv μ (step1Source_mem_jtBox μ i) (jtTarget_mem_jtBox μ (σ i))).symm (P i)
  let q := (jtBoxWalkEquiv μ (step1Source_mem_jtBox μ j) (jtTarget_mem_jtBox μ (σ j))).symm (P j)
  have hdisj : TauCeti.AreVertexDisjoint p q := areVertexDisjoint_jtBox_symm μ _ _ _ _ (hnon hij.ne)
  have hrow := μ.rowLen_anti (n - 1 - (σ i : ℕ)) (n - 1 - (σ j : ℕ)) (by omega)
  have hi_lt_j : (i : ℕ) < (j : ℕ) := hij; have hj_lt_n : (j : ℕ) < n := j.isLt
  have hy_start : (step1Source n j).2 ≤ (n : ℤ) - (i : ℕ) - 1 := by dsimp [step1Source]; omega
  have hy_end : ¬ ((jtTarget n μ (σ j)).2 ≤ (n : ℤ) - (i : ℕ) - 1) := by dsimp [jtTarget]; omega
  obtain ⟨a, b, e, he_mem, ha_le, hb_gt⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem
      (C := {z : ℤ × ℤ | z.2 ≤ (n : ℤ) - (i : ℕ) - 1}) q hy_start hy_end
  change a.2 ≤ (n : ℤ) - (i : ℕ) - 1 at ha_le; change ¬ (b.2 ≤ (n : ℤ) - (i : ℕ) - 1) at hb_gt
  rcases (latticeDigraph_adj _ _).mp e.down with ⟨_, ha2⟩ | ⟨_, hb2⟩
  · exact hb_gt (ha2 ▸ ha_le)
  · have hb_y : b.2 = (n : ℤ) - (i : ℕ) := by omega
    obtain ⟨q₁, q₂, hq_eq⟩ :=
      Quiver.Path.exists_eq_comp_of_mem_vertices q (mem_vertices_of_mem_arrows he_mem).2
    have hb_x : (j : ℤ) + 1 ≤ b.1 :=
      (fst_le_of_mem_vertices_latticeWalk q₁ (Quiver.Path.end_mem_vertices q₁)).1
    apply not_areVertexDisjoint_of_cross p q₂
      (by dsimp [step1Source]; omega) rfl (by dsimp [step1Source]; omega)
      (by dsimp [jtTarget]; omega)
    rw [TauCeti.areVertexDisjoint_iff]; intro v hvp hvq₂
    refine TauCeti.areVertexDisjoint_iff.mp hdisj v hvp ?_
    rw [hq_eq, TauCeti.ArrowWalk.vertices_comp, List.mem_append]; exact .inr hvq₂

private lemma vertices_eq_vertWalk_of_fst_eq {x : ℤ} {u z : ℤ × ℤ} (hux : u.1 = x) (hzx : z.1 = x)
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom u z) :
    q.vertices = (vertWalk x u.2 z.2 (fst_le_and_snd_le_of_latticeWalk q).2).vertices := by
  induction q with
  | nil =>
    have hu : u = (x, u.2) := Prod.ext hux rfl
    rw [TauCeti.ArrowWalk.vertices_nil, vertices_vertWalk_self, ← hu]
  | @cons mid z' q' e ih =>
    have hmid_le := fst_le_and_snd_le_of_latticeWalk q'
    rcases (latticeDigraph_adj _ _).mp e.down with ⟨hx, _⟩ | ⟨hx, hy⟩
    · omega
    · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, ih (hx.symm.trans hzx)]
      have hz'_eq : z' = (x, mid.2 + 1) := Prod.ext hzx hy
      have hcongr : ∀ y₂ y₂' (_ : y₂ = y₂') (h1 : u.2 ≤ y₂) (h2 : u.2 ≤ y₂'),
          (vertWalk x u.2 y₂ h1).vertices = (vertWalk x u.2 y₂' h2).vertices := by
        rintro _ _ rfl _ _; rfl
      rw [hcongr z'.2 (mid.2 + 1) hy _ (by omega), vertices_vertWalk_succ x u.2 mid.2 hmid_le.2,
        hz'_eq]

private lemma eq_vertWalk_of_fst_eq {x y₁ y₂ : ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y₁) (x, y₂)) :
    q = vertWalk x y₁ y₂ (fst_le_and_snd_le_of_latticeWalk q).2 :=
  TauCeti.ArrowWalk.vertices_injective
    (vertices_eq_vertWalk_of_fst_eq (rfl : (x, y₁).1 = x) (rfl : (x, y₂).1 = x) q)

/-- Vertical prefix walk from `jtSource i` to `step1Source n i`. -/
def step1PrefixWalk (n : ℕ) (i : Fin n) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (jtSource i) (step1Source n i) :=
  vertWalk ((i : ℤ) + 1) 1 ((n : ℤ) - (i : ℕ)) (by have := i.isLt; omega)

lemma mem_vertices_step1PrefixWalk_iff (n : ℕ) (i : Fin n) (v : ℤ × ℤ) :
    v ∈ (step1PrefixWalk n i).vertices ↔
      v.1 = (i : ℤ) + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ (n : ℤ) - (i : ℕ) :=
  mem_vertices_vertWalk_iff ((i : ℤ) + 1) 1 ((n : ℤ) - (i : ℕ)) (by have := i.isLt; omega) v

/-- Truncates each path in `P : JTNonIntersecting n μ` at `step1Source n i`. -/
noncomputable def jtToStep1NonIntersecting {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (P : JTNonIntersecting n μ) : Step1NonIntersecting n μ := by
  refine ⟨fun i ↦ jtBoxWalkEquiv μ (step1Source_mem_jtBox μ i) (jtTarget_mem_jtBox μ i)
    (TauCeti.splitSuffix (jtUnboxWalk μ P i) (step1Source_mem_vertices_jt hμ P i)), ?_⟩
  intro i j hij; dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [areVertexDisjoint_latticeWalkEquivBox_iff, TauCeti.areVertexDisjoint_iff]
  intro v hvi hvj
  have hmem : ∀ (k : Fin n),
      v ∈ (TauCeti.splitSuffix (jtUnboxWalk μ P k)
        (step1Source_mem_vertices_jt hμ P k)).vertices →
      v ∈ (jtUnboxWalk μ P k).vertices := fun k hk ↦ by
    rw [← TauCeti.splitPrefix_comp_splitSuffix (jtUnboxWalk μ P k)
      (step1Source_mem_vertices_jt hμ P k), TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact .inr hk
  exact TauCeti.areVertexDisjoint_iff.mp (areVertexDisjoint_jtBox_symm μ _ _ _ _ (P.2 hij))
    v (hmem i hvi) (hmem j hvj)

/-- Prepends `step1PrefixWalk n i` to each path in `P' : Step1NonIntersecting n μ`. -/
noncomputable def step1ToJtNonIntersecting {n : ℕ} {μ : YoungDiagram}
    (P' : Step1NonIntersecting n μ) : JTNonIntersecting n μ := by
  have hlt_disj : ∀ {i j : Fin n}, (i : ℕ) < (j : ℕ) → TauCeti.AreVertexDisjoint
      ((step1PrefixWalk n i).comp (step1UnboxWalk μ P' i))
      ((step1PrefixWalk n j).comp (step1UnboxWalk μ P' j)) := fun {i j} hij ↦ by
    rw [TauCeti.areVertexDisjoint_iff]; intro v hvi hvj
    have hdisj' := areVertexDisjoint_jtBox_symm μ _ _ _ _ (P'.2 (Fin.ne_of_lt hij))
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hvi hvj
    rcases hvi with hvi_pref | hvi_suf <;> rcases hvj with hvj_pref | hvj_suf
    · have := (mem_vertices_step1PrefixWalk_iff n i v).mp (List.mem_of_mem_dropLast hvi_pref)
      have := (mem_vertices_step1PrefixWalk_iff n j v).mp (List.mem_of_mem_dropLast hvj_pref); omega
    · have := (mem_vertices_step1PrefixWalk_iff n i v).mp (List.mem_of_mem_dropLast hvi_pref)
      have := (fst_le_of_mem_vertices_latticeWalk (step1UnboxWalk μ P' j) hvj_suf).1
      dsimp [step1Source] at this; omega
    · have := (mem_vertices_step1PrefixWalk_iff n j v).mp (List.mem_of_mem_dropLast hvj_pref)
      have := (snd_le_of_mem_vertices_latticeWalk (step1UnboxWalk μ P' i) hvi_suf).1
      dsimp [step1Source] at this; omega
    · exact TauCeti.areVertexDisjoint_iff.mp hdisj' v hvi_suf hvj_suf
  refine ⟨fun i ↦ jtBoxWalkEquiv μ (jtSource_mem_jtBox μ i) (jtTarget_mem_jtBox μ i)
    ((step1PrefixWalk n i).comp (step1UnboxWalk μ P' i)), fun i j hne ↦ ?_⟩
  dsimp only [Equiv.Perm.coe_one, id_eq]; rw [areVertexDisjoint_latticeWalkEquivBox_iff]
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim hlt_disj fun h ↦ (hlt_disj h).symm

/-- Weight-preserving bijection between non-intersecting path tuples (`σ = 1`) from `jtSource`
and from `step1Source n` to `jtTarget n μ`. -/
noncomputable def jtNonIntersectingEquivStep1NonIntersecting {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) : JTNonIntersecting n μ ≃ Step1NonIntersecting n μ where
  toFun := jtToStep1NonIntersecting hμ
  invFun := step1ToJtNonIntersecting
  left_inv P := Subtype.ext <| funext fun i ↦ by
    apply (jtBoxWalkEquiv μ (jtSource_mem_jtBox μ i) (jtTarget_mem_jtBox μ i)).symm.injective
    have hpref_eq : TauCeti.splitPrefix (jtUnboxWalk μ P i)
        (step1Source_mem_vertices_jt hμ P i) = step1PrefixWalk n i := eq_vertWalk_of_fst_eq _
    change jtUnboxWalk μ (step1ToJtNonIntersecting (jtToStep1NonIntersecting hμ P)) i =
      jtUnboxWalk μ P i
    dsimp only [jtUnboxWalk, step1ToJtNonIntersecting, jtToStep1NonIntersecting, step1UnboxWalk]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← hpref_eq,
      TauCeti.splitPrefix_comp_splitSuffix]
  right_inv P' := Subtype.ext <| funext fun i ↦ by
    apply (jtBoxWalkEquiv μ (step1Source_mem_jtBox μ i) (jtTarget_mem_jtBox μ i)).symm.injective
    have hacyc : @TauCeti.Quiver.IsAcyclic (ℤ × ℤ) ⟨latticeDigraph.AdjHom⟩ :=
      Digraph.isAcyclic_iff_quiverIsAcyclic.mp isAcyclic_latticeDigraph
    have hwalk : jtUnboxWalk μ (step1ToJtNonIntersecting P') i =
        (step1PrefixWalk n i).comp (step1UnboxWalk μ P' i) := Equiv.symm_apply_apply _ _
    change step1UnboxWalk μ (jtToStep1NonIntersecting hμ (step1ToJtNonIntersecting P')) i =
      step1UnboxWalk μ P' i
    dsimp only [step1UnboxWalk, jtToStep1NonIntersecting]
    rw [Equiv.symm_apply_apply]
    exact (TauCeti.splitPrefix_splitSuffix_eq_of_comp hacyc _
      (step1PrefixWalk n i) (step1UnboxWalk μ P' i) hwalk).2

private lemma latticeWalkWeight_jt_eq_one_of_fst_eq {R : Type*} [CommRing R] (x : ℤ → R)
    {u v : ℤ × ℤ} (q : TauCeti.ArrowWalk latticeDigraph.AdjHom u v)
    (hq : ∀ w ∈ q.vertices, w.1 = u.1) : latticeWalkWeight (jacobiTrudiWeight x) q = 1 := by
  induction q with
  | nil => simp
  | @cons b c q' arr ih =>
    have hq' : ∀ w ∈ q'.vertices, w.1 = u.1 := fun w hw ↦ hq w (by
      change w ∈ (TauCeti.ArrowWalk.cons q' arr).vertices
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl hw)
    have hb1 : b.1 = u.1 := hq' b (Quiver.Path.end_mem_vertices q')
    have hc1 : c.1 = u.1 := hq c (Quiver.Path.end_mem_vertices (TauCeti.ArrowWalk.cons q' arr))
    rw [latticeWalkWeight_cons, ih hq', one_mul, jacobiTrudiWeight_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma latticeWalkWeight_jt_eq_mainWeight_of_add_ge {R : Type*} [CommRing R] (x : ℤ → R)
    {n : ℕ} (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) {a b : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
    (hq : ∀ w ∈ q.vertices, (n : ℤ) + 1 ≤ w.1 + w.2) :
    latticeWalkWeight (jacobiTrudiWeight x) q = latticeWalkWeight (mainWeight x) q := by
  induction q with
  | nil => simp
  | @cons u' v' q' arr ih =>
    have hq' : ∀ w ∈ q'.vertices, (n : ℤ) + 1 ≤ w.1 + w.2 := fun w hw ↦ hq w (by
      change w ∈ (TauCeti.ArrowWalk.cons q' arr).vertices
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl hw)
    rw [latticeWalkWeight_cons, latticeWalkWeight_cons, ih hq',
      mainWeight_eq_jacobiTrudiWeight_of_add_ge x hx (hq' u' (Quiver.Path.end_mem_vertices q'))]

/-- **Section 3 Step 1 (Equation 1)**: when `x k = 0` for all `k ≥ n + 1`, the determinant of
`latticePathWeightSum (mainWeight x) (step1Source n i) (jtTarget n μ j)` equals the `n`-variable
Schur polynomial `TauCeti.diagramSchurPoly n R μ` evaluated at `i ↦ x (i + 1)`. -/
theorem det_latticePathWeightSum_mainWeight_step1Source_eq {R : Type*} [CommRing R] (x : ℤ → R)
    (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) :
    (Matrix.of fun i j : Fin n ↦
        latticePathWeightSum (mainWeight x) (step1Source n i) (jtTarget n μ j)).det =
      MvPolynomial.aeval (fun i : Fin n ↦ x ((i : ℤ) + 1)) (TauCeti.diagramSchurPoly n R μ) := by
  classical
  rw [aeval_diagramSchurPoly_eq_det_hsymmInt x n μ hμ,
    ← det_latticePathWeightSum_jacobiTrudiWeight_eq_det_hsymmInt x n μ,
    det_latticePathWeightSum_eq_sum_nonIntersecting_id (mainWeight x)
      (step1Source n) (jtTarget n μ) (step1Source_mem_jtBox μ) (jtTarget_mem_jtBox μ)
      (fun _ hσ P' ↦ not_isNonIntersecting_step1_of_ne_one μ hσ P'),
    det_latticePathWeightSum_eq_sum_nonIntersecting_id (jacobiTrudiWeight x)
      jtSource (jtTarget n μ) (jtSource_mem_jtBox μ) (jtTarget_mem_jtBox μ)
      (fun _ hσ P ↦ not_isNonIntersecting_jt_of_ne_one μ hσ P)]
  have hQ : @TauCeti.Quiver.IsAcyclic ↥(jtBox n μ : Set (ℤ × ℤ))
      ⟨(latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom⟩ :=
    Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph _ _)
  rw [← Finset.sum_coe_sort (TauCeti.nonIntersectingFinset hQ _ _ 1),
    ← Finset.sum_coe_sort (TauCeti.nonIntersectingFinset hQ _ _ 1)]
  let e1 :
      ↥(TauCeti.nonIntersectingFinset hQ (fun i ↦ ⟨jtSource i, jtSource_mem_jtBox μ i⟩)
        (fun j ↦ ⟨jtTarget n μ j, jtTarget_mem_jtBox μ j⟩) 1) ≃ JTNonIntersecting n μ :=
    Equiv.subtypeEquivRight (fun _ ↦ TauCeti.mem_nonIntersectingFinset hQ)
  let e2 : Step1NonIntersecting n μ ≃
      ↥(TauCeti.nonIntersectingFinset hQ (fun i ↦ ⟨step1Source n i, step1Source_mem_jtBox μ i⟩)
        (fun j ↦ ⟨jtTarget n μ j, jtTarget_mem_jtBox μ j⟩) 1) :=
    (Equiv.subtypeEquivRight (fun _ ↦ TauCeti.mem_nonIntersectingFinset hQ)).symm
  let e := (e1.trans (jtNonIntersectingEquivStep1NonIntersecting hμ)).trans e2
  symm; refine Fintype.sum_equiv e _ _ fun P ↦ ?_
  simp only [TauCeti.pathTupleWeight_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  let pi := jtUnboxWalk μ (e1 P) i
  let suf := TauCeti.splitSuffix pi (step1Source_mem_vertices_jt hμ (e1 P) i)
  have hpref_one : latticeWalkWeight (jacobiTrudiWeight x)
      (TauCeti.splitPrefix pi (step1Source_mem_vertices_jt hμ (e1 P) i)) = 1 :=
    latticeWalkWeight_jt_eq_one_of_fst_eq x _ fun w hw ↦ by
      have h1 := fst_le_of_mem_vertices_latticeWalk
        (TauCeti.splitPrefix pi (step1Source_mem_vertices_jt hμ (e1 P) i)) hw
      dsimp [jtSource, step1Source] at h1; exact le_antisymm h1.2 h1.1
  calc
    TauCeti.pathWeight (fun u v _ ↦ jacobiTrudiWeight x u.1 v.1) (P.1 i)
      = latticeWalkWeight (jacobiTrudiWeight x) pi := by
        rw [latticeWalkWeight_def, ← pathWeight_latticeWalkEquivBox_symm]; rfl
    _ = latticeWalkWeight (jacobiTrudiWeight x)
          (TauCeti.splitPrefix pi (step1Source_mem_vertices_jt hμ (e1 P) i)) *
        latticeWalkWeight (jacobiTrudiWeight x) suf := by
        conv_lhs =>
          rw [(TauCeti.splitPrefix_comp_splitSuffix pi
            (step1Source_mem_vertices_jt hμ (e1 P) i)).symm]
          exact latticeWalkWeight_comp _ _ _
    _ = latticeWalkWeight (mainWeight x) suf := by
        rw [hpref_one, one_mul]
        exact latticeWalkWeight_jt_eq_mainWeight_of_add_ge x hx suf fun w hw ↦
          add_ge_of_mem_vertices_step1 i suf hw
    _ = TauCeti.pathWeight (fun u v _ ↦ mainWeight x u.1 v.1) ((e P).1 i) := by
        have hpw' := pathWeight_latticeWalkEquivBox (1, 1)
          ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ)) (step1Source_mem_jtBox μ i)
          (jtTarget_mem_jtBox μ i) (fun u v ↦ mainWeight x u v) suf
        exact (latticeWalkWeight_def (mainWeight x) suf).trans hpw'.symm

/-- Concrete `Fin 2` non-vacuity witness on staircase partition `(2, 1)` (`s_{(2,1)}(1, 2) = 6 ≠ 0`)
verifying both the Jacobi–Trudi LGV determinant and the Section 3 Step 1 determinant. -/
theorem jacobiTrudiLGV_witness_fin_two :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    let x : ℤ → ℤ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0
    MvPolynomial.aeval (fun i : Fin 2 ↦ x ((i : ℤ) + 1)) (TauCeti.diagramSchurPoly 2 ℤ μ) = 6 ∧
      (Matrix.of fun i j : Fin 2 ↦
        latticePathWeightSum (mainWeight x) (step1Source 2 i) (jtTarget 2 μ j)).det = 6 := by
  intro μ x
  have hμ : μ.colLen 0 ≤ 2 := by
    have hlen : μ.rowLens.length = 2 := YoungDiagram.rowLens_length_ofRowLens (by decide)
    rw [YoungDiagram.length_rowLens] at hlen; exact hlen.le
  have hx : ∀ k : ℤ, (2 : ℤ) + 1 ≤ k → x k = 0 := fun k hk ↦ by simp only [x]; split_ifs <;> omega
  have hr0 : μ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have hr1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩
  have heval (d : ℕ) : MvPolynomial.aeval (fun k : Fin 2 ↦ x ((k : ℤ) + 1))
      (TauCeti.hsymmInt (Fin 2) ℤ (d : ℤ)) =
      ∑ i ∈ Finset.range (d + 1), x 1 ^ i * x 2 ^ (d - i) := by
    rw [TauCeti.hsymmInt_of_nonneg (Int.natCast_nonneg d)]
    exact (TauCeti.eval_hsymm_fin_two (fun k : Fin 2 ↦ x ((k : ℤ) + 1)) d).symm ▸ rfl
  have hschur : MvPolynomial.aeval (fun i : Fin 2 ↦ x ((i : ℤ) + 1))
      (TauCeti.diagramSchurPoly 2 ℤ μ) = 6 := by
    rw [aeval_diagramSchurPoly_eq_det_hsymmInt x 2 μ hμ, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hr0, hr1]
    rw [show ((2 : ℕ) - (0 : ℕ) + (0 : ℕ) : ℤ) = (2 : ℕ) by norm_num,
      show ((2 : ℕ) - (0 : ℕ) + (1 : ℕ) : ℤ) = (3 : ℕ) by norm_num,
      show ((1 : ℕ) - (1 : ℕ) + (0 : ℕ) : ℤ) = (0 : ℕ) by norm_num,
      show ((1 : ℕ) - (1 : ℕ) + (1 : ℕ) : ℤ) = (1 : ℕ) by norm_num,
      heval 2, heval 3, heval 0, heval 1]
    simp only [x]; decide
  exact ⟨hschur, by rw [det_latticePathWeightSum_mainWeight_step1Source_eq x 2 μ hμ hx, hschur]⟩

end StepOne
end Papers.arxiv_2003_09215
