# On the Cardinality of Sets in $\mathbf{R}^d$ Obeying a Slightly Obtuse Angle Bound

Lean 4 formalization of Tongseok Lim and Robert J. McCann, *On the cardinality of sets in ${\bf R}^d$ obeying a slightly obtuse angle bound* (`arXiv:2007.13871v4`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Tongseok Lim and Robert J. McCann, *On the cardinality of sets in ${\bf R}^d$ obeying a slightly obtuse angle bound* (`arXiv:2007.13871v4`, `main.tex` prior to `\end{document}`). None of these items affect Proposition 2.4 or the paper's main result, Theorem 1.3.

---

### 1. Omitted Hemisphere / Small-Diameter Hypothesis in Theorem 2.3

- **Source location**: `arXiv:2007.13871v4`, Section 2, Theorem 2.3 (`main.tex:697–700`).
- **Source statement**: For $R \in (0, \pi/2)$, if $H \subset \mathbb{S}^d$ satisfies $\mathrm{diam}\,H \le 2\arcsin(\sin(\theta_d/2)\sin R) \in (0, \pi)$, then $H$ can be contained in a closed ball of radius $R$ in $\mathbb{S}^d$.
- **Note**: In Dekster's paper (*Acta Math. Hungar.* **67** (1995), Theorem 2), the spherical Jung bound requires $H \subset \mathbb{S}^d$ to be contained in an open or closed hemisphere (or, equivalently without a hemisphere hypothesis, to have spherical diameter strictly less than $\theta_{d+1}$). Without this condition, let $H \subset \mathbb{S}^d$ ($d \ge 1$) be the $d + 2$ vertices of a regular $(d + 1)$-simplex inscribed in $\mathbb{S}^d$ and set $R = \eta_d(\theta_{d+1}) \in (0, \pi/2)$. Every distinct pair in $H$ has spherical distance $\theta_{d+1} = 2\arcsin(\sin(\theta_d/2)\sin R) \in (0, \pi)$, yet $\sum_{w \in H} w = 0$, so no $u_0 \in \mathbb{S}^d$ can satisfy $\langle u_0, w \rangle \ge \cos R > 0$ for all $w \in H$. In Proposition 2.4, $H$ consists of normalized edge vectors emanating from an extreme point $v_i$ of a convex polytope, which lie strictly inside an open hemisphere determined by a supporting hyperplane exposing $\{v_i\}$, so the downstream proof goes through unchanged.
- **Lean counterexample**: `Papers.arxiv_2007_13871.dekster_counterexample` (`Papers/arxiv_2007_13871/PolytopeBound.lean`).
- **Lean amended statements**: `Papers.arxiv_2007_13871.dekster_sphere_ball_of_mem_closedHemisphere` and `Papers.arxiv_2007_13871.dekster_sphere_ball_of_sphericalDist_lt` (`Papers/arxiv_2007_13871/PolytopeBound.lean`).

---

### 2. Boundary Case $n = 3$ and Finite-Range Conditions in Theorem A.1

- **Source location**: `arXiv:2007.13871v4`, Appendix A, Theorem A.1 (`main.tex:836–843`) and its proof (`main.tex:847–878`).
- **Source statement and proof steps**:
  1. *Covering bound* (`main.tex:837–839`, `873–877`): For $d \ge 2$, $n \ge 3$, and $0 < \bar\rho < \pi$, if $C_d : [0, \infty) \to (0, \infty)$ satisfies **(Covering)**, then $\pi - \alpha_d(n) < C_d(\bar\rho) / (-1 + \log_2 |n - 1|)^{1/(d-1)}$.
  2. *Packing bound* (`main.tex:840–843`, `847–860`): If $0 < \bar\rho < \pi/2$ and $c_d : [0, \infty) \to (0, \infty)$ satisfies **(Packing)**, then $c_d(\bar\rho) / (1 + \log_2 n)^{1/(d-1)} < \pi - \alpha_d(n)$ provided $n > (d - 1)\log_2(c_d(\bar\rho)/\bar\rho)$, proved by choosing $\rho \in (0, \bar\rho)$ and $m > (c_d(\bar\rho)/\rho)^{d-1}$ with $n \le 2^m$.
- **Note**:
  1. At $n = 3$, $|n - 1| = 2$, so $-1 + \log_2 |3 - 1| = 0$ and the denominator $(-1 + \log_2 |n - 1|)^{1/(d-1)}$ vanishes while $\pi - \alpha_d(3) = 2\pi/3 > 0$. Moreover, for $n \ge 4$ ($m = \lfloor \log_2(n - 1) \rfloor \ge 1$), choosing $\rho \in (0, \bar\rho)$ with $(C_d(\bar\rho)/\rho)^{d-1} \le m + 1$ requires $(C_d(\bar\rho)/\bar\rho)^{d-1} < \lfloor \log_2(n - 1) \rfloor + 1$ (whereas when $\bar\rho \ge 2\pi/3$, the inequality $\pi - \alpha_d(n) \le 2\pi/3 \le \bar\rho$ makes the bound hold unconditionally for all $n \ge 4$).
  2. In the packing proof (`main.tex:848–860`), setting $m = \lceil \log_2 n \rceil$ (so $n \le 2^m$) and choosing $\rho \in (0, \bar\rho)$ with $m > (c_d(\bar\rho)/\rho)^{d-1}$ requires $(c_d(\bar\rho)/\bar\rho)^{d-1} < \lceil \log_2 n \rceil$, i.e. $\log_2 \lceil \log_2 n \rceil > (d - 1)\log_2(c_d(\bar\rho)/\bar\rho)$ rather than the single-logarithm condition $n > (d - 1)\log_2(c_d(\bar\rho)/\bar\rho)$. The equivalent cardinality bounds (A.3) for $N_d(\theta)$ when $\theta \in (\pi - \bar\rho, \pi)$ are unaffected and hold unconditionally.
- **Lean counterexamples**: `Papers.arxiv_2007_13871.covering_bound_counterexample_three` (`Papers/arxiv_2007_13871/Appendix.lean`), `Papers.arxiv_2007_13871.covering_proof_step_counterexample_four`, and `Papers.arxiv_2007_13871.packing_threshold_step_counterexample` (`Papers/arxiv_2007_13871/PolytopeBound.lean`), all instantiated on concrete profiles constructed in `exists_isLineCoveringProfile` and `exists_isLinePackingProfile`.
- **Lean amended statements**: `Papers.arxiv_2007_13871.finite_size_erdos_furedi_covering`, `Papers.arxiv_2007_13871.finite_size_erdos_furedi_covering_of_two_pi_div_three_le`, `Papers.arxiv_2007_13871.finite_size_erdos_furedi_packing`, `Papers.arxiv_2007_13871.finite_size_erdos_furedi_packing_of_logb`, `Papers.arxiv_2007_13871.maxCardAngle_lt_of_isLineCoveringProfile`, and `Papers.arxiv_2007_13871.lt_maxCardAngle_of_isLinePackingProfile` (`Papers/arxiv_2007_13871/Appendix.lean`).

---

### 3. Parenthetical Value of $\alpha_3(4)$ in Appendix A

- **Source location**: `arXiv:2007.13871v4`, Appendix A (`main.tex:768`).
- **Source remark**: Following the definition $\alpha_d(n) := \inf_{P \subset \mathbf{R}^d, |P| = n} \angle P$, the prose gives the examples `$\alpha_d(3) = \pi/3 = 60^\circ$, $\alpha_3(4) \approx 109.5^\circ$`.
- **Note**: While $\theta_3 = \arccos(-1/3) \approx 109.5^\circ$ is the central angle formed at the origin by four points in $\mathbf{R}^3$ whose convex hull contains $0$, the minimax triple angle among four points in $\mathbf{R}^3$ is $\alpha_3(4) = \pi/3 = 60^\circ$, attained by the four vertices of a regular tetrahedron (every face of which is an equilateral triangle).
- **Lean verification**: `Papers.arxiv_2007_13871.minimaxAngle_three_four` (`Papers/arxiv_2007_13871/AppendixCore.lean`) and `Papers.arxiv_2007_13871.minimaxAngle_three_four_ne_theta_three` (`Papers/arxiv_2007_13871/PolytopeBound.lean`).

## Source & Attribution

- **Title**: *On the cardinality of sets in ${\bf R}^d$ obeying a slightly obtuse angle bound*
- **Author(s)**: Tongseok Lim, Robert J. McCann
- **Copyright**: Copyright © 2020 by the authors.
- **Source**: https://arxiv.org/abs/2007.13871v4 (`arXiv:2007.13871v4`); arXiv math.MG (2020, v4 revised 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Every theorem, proposition, corollary, claim, remark, and quantitative example in the compiled manuscript (`arXiv:2007.13871v4`, Sections 1–2 and Appendix A through `\end{document}`) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2007_13871`, with no external megatheorems or unproved hypotheses.

For a subset $A \subset \mathbf{R}^d$, let $\angle A \in [0, \pi]$ denote the smallest upper bound on the unoriented angle $\angle xyz$ over all triples $x, y, z \in A$ with $x \ne y$ and $z \ne y$, and let

$$\theta_d := \arccos\!\left(-\frac{1}{d}\right) \in \left(\frac{\pi}{2}, \pi\right)$$

denote the central angle of a regular $d$-simplex. While sets obeying $\angle A \le \pi/2$ satisfy the sharp Danzer–Grünbaum bound $|A| \le 2^d$, sets obeying a fixed obtuse bound $\angle A \le \theta \in (\pi/2, \pi)$ can grow doubly exponentially in $d$. Lim and McCann establish an explicit geometric upper bound in the slightly obtuse regime $\angle A \le \theta < \theta_{d+1}$ for $A \subset \mathbf{R}^{d+1}$ ($d \ge 1$):

1. **Simplex inner-product bound and convex position (Section 2)**: If $\{v_0, \dots, v_d\} \subset \mathbf{R}^d \setminus \{0\}$ ($d \ge 2$) are vertices of a $d$-simplex containing $0$ in its convex hull and $w_i = v_i / |v_i|$, then $\min_{i < j} w_i \cdot w_j \le -1/d$, with equality if and only if $\mathrm{conv}\{w_0, \dots, w_d\}$ is a regular simplex. By Carathéodory's theorem, any $A \subset \mathbf{R}^d$ with $\angle A < \theta_d$ is finite and forms the extreme-point set of the convex polytope $\mathrm{conv}(A)$.
2. **Spherical Jung bound, Gauss–Bonnet normal partition, and main cardinality bound (Sections 1–2)**: At each vertex $v_i$ of a full-dimensional convex polytope $\mathrm{conv}(V) \subset \mathbf{R}^{d+1}$ with $\angle V \le \theta < \theta_d$, a supporting hyperplane places the normalized edge directions in a hemisphere of $\mathbb{S}^d$, so Dekster's spherical Jung theorem encloses $V$ in a circular cone $v_i + C_{u_i, \eta_d(\theta)}$ of half-angle $\eta_d(\theta) = \arcsin(\sin(\theta/2)/\sin(\theta_d/2)) \in (0, \pi/2)$. Since the outward unit normal cones at distinct vertices partition $\mathbb{S}^d$ up to measure zero, $|V| \le 1 / f_d(\eta_d(\theta))$, where $f_d(\eta)$ is the normalized spherical cap measure of outward normals to $C_{u, \eta}$. Induction on affine dimension yields $|A| \le 1 / f_d(\eta_d(\theta))$ for all $A \subset \mathbf{R}^{d+1}$ with $\angle A \le \theta < \theta_{d+1}$.
3. **Dimensional monotonicity, low-dimensional formulas, and asymptotics (Section 1)**: $f_d(\eta)$ decreases strictly in both $\eta \in (0, \pi/2)$ and $d \ge 1$, so $d \mapsto 1 / f_d(\eta_d(\theta))$ increases strictly with $d$. Explicit formulas are proved for $d = 1$ ($f_1(\eta_1(\theta))^{-1} = 2\pi / (\pi - \theta)$) and $d = 2$ ($f_2(\eta) = \frac{1}{2}(1 - \cos(\pi/2 - \eta))$, $f_2(\eta_2(\pi/2))^{-1} = 2(3 + \sqrt{6}) \approx 10.9$), together with the high-dimensional upper bound $f_d(\eta_d(\pi/2))^{-1} < 2 (\pi/2)^{2d-1} e^{(d\log d)/2}$ for all $d \ge 2$.
4. **Finite-size Erdős–Füredi bounds (Appendix A)**: On real projective space $\mathbb{P}_{\mathbb{R}}(\mathbf{R}^d)$, spherical line-covering and line-packing profiles combine with Szekeres's monochromatic odd-cycle lemma on $2^m + 1$ vertices and an iterative stretched-hypercube construction on $2^m$ points to yield quantitative finite-size upper and lower bounds on $\pi - \alpha_d(n)$ and $N_d(\theta)$, as well as unconditional finiteness of every $A \subset \mathbf{R}^d$ with $\angle A \le \theta < \pi$.

## Module Map & Main Declarations

| File | Paper section | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2007_13871/Defs.lean` | Section 1 (Def. 1.1, Thm. 1.3 setup, Rem. 1.4, Ex. 1.5, Claim 1.6) | `angleBound`, `theta`, `eta`, `cone`, `coneCurvature`, `invConeCurvatureBound`, `coneCurvature_eq_toSphere`, `coneCurvature_eq_hausdorff`, `coneCurvature_anti_eta`, `coneCurvature_anti_dim`, `inv_coneCurvature_strictMono_dim`, `invConeCurvatureBound_mono_dim`, `inv_coneCurvature_one_eq`, `inv_coneCurvature_two_pi_div_two_eq`, `inv_coneCurvature_eta_pi_div_two_lt`, `inv_coneCurvature_eta_pi_div_two_asymptotic` |
| `Papers/arxiv_2007_13871/DanzerGrunbaum.lean` | Section 1 (Erdős / Danzer–Grünbaum $|A| \le 2^d$ & hypercube sharpness) | `angleBound_le_pi_div_two_iff_inner_nonneg`, `finset_card_le_two_pow_of_angleBound_le_pi_div_two`, `card_le_two_pow_of_angleBound_le_pi_div_two`, `encard_le_two_pow_of_angleBound_le_pi_div_two`, `finite_and_ncard_hypercubeVertices`, `angleBound_hypercubeVertices_le_pi_div_two`, `angleBound_hypercubeVertices_eq_pi_div_two` (on `BooleanCube.hypercubeVertices`) |
| `Papers/arxiv_2007_13871/Simplex.lean` | Section 2 (Prop. 2.1, Cor. 2.2) | `simplex_exists_inner_le`, `simplex_sInf_inner_le`, `simplex_inner_eq_iff_regular`, `simplex_sInf_inner_eq_iff_regular`, `convexIndependent_of_angle_lt_arccos`, `extremePoints_convexHull_eq_of_angle_lt_arccos`, `finite_of_angle_lt_arccos`, `isPolytope_convexHull_and_extremePoints_eq_of_angle_lt_arccos`, `isPolytope_convexHull_and_extremePoints_eq_of_angleBound_lt_theta`, `planarRegularSimplex_sInf_inner_eq_and_angle_lt` |
| `Papers/arxiv_2007_13871/PolytopeBound.lean` | Sections 1–2 (Thm. 1.3, Thm. 2.3, Prop. 2.4) & cross-module witnesses | `dekster_counterexample`, `dekster_sphere_ball_of_mem_closedHemisphere`, `dekster_sphere_ball_of_sphericalDist_lt`, `polytope_card_le`, `polytope_isPolytope_ncard_le`, `card_le_invConeCurvatureBound`, `encard_le_invConeCurvatureBound`, `maxCardAngle_succ_le_invConeCurvatureBound`, `finset_card_le_invConeCurvatureBound`, `stretchedOctahedron_witness` |
| `Papers/arxiv_2007_13871/AppendixCore.lean` | Appendix A foundations | `minimaxAngle`, `minimaxAngle_mono`, `minimaxAngle_three`, `minimaxAngle_three_four`, `maxCardAngle`, `le_maxCardAngle_iff`, `quantumAngle_mk_eq_min_angle` (on `Projectivization.quantumAngle`), `IsLinePackingProfile`, `IsLineCoveringProfile`, `not_isLineCoveringProfile_two_four` |
| `Papers/arxiv_2007_13871/Appendix.lean` | Appendix A (Thm. A.1, Eqs. (A.2)–(A.3)) | `exists_monochromatic_odd_cycle`, `pi_sub_le_minimaxAngle_of_line_cover`, `minimaxAngle_two_pow_le_of_line_packing`, `finite_size_erdos_furedi_covering`, `finite_size_erdos_furedi_covering_of_two_pi_div_three_le`, `finite_size_erdos_furedi_packing`, `maxCardAngle_lt_of_isLineCoveringProfile`, `lt_maxCardAngle_of_isLinePackingProfile`, `exists_isLineCoveringProfile`, `exists_isLinePackingProfile`, `finite_of_angleBound_lt_pi`, `covering_bound_counterexample_three` |
