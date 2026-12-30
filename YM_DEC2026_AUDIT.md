# Technical Audit: Five December 2026 Yang-Mills Mass-Gap Preprints

Date: 2026-12-30 (UTC)
Auditor: Jarett Dunn (`@staccoverflow`)
Companion Lean 4.37.1 proof: [YMBootstrapGapObstruction.lean](YMBootstrapGapObstruction.lean)

None of the five audited papers claims an unconditional solution to the 4D continuum Clay Millennium Yang-Mills Existence and Mass Gap problem. This note records verified structural scope, exact line-cited formulas, independent Python cross-checks, and Lean 4.37.1 formalization status for each preprint.

## Summary Matrix

| arXiv ID | Author | Regime | Rigorous Mass-Gap Claim? | Key Structural Finding |
|---|---|---|---|---|
| `2612.42170v1` | Xizhe Liu | (2+1)D U(1), SU(2) Hamiltonian lattice YM, infinite spatial lattice | Upper bounds only (SDP) | Exact `SU(2)` adjugate single-trace reduction and `U(1)` odd-`E` shift verified; moment SDPs (`M^H, M^G, M~^Delta`) can stay strictly PD even as `delta -> 0+` when finite bases mix light and heavy modes |
| `2612.30552v1` | Arshid Shabir | 4D continuum pure Wilson YM (`28,794L`) | Strictly conditional | `thm:conditional-main` assumes `hyp:uvir` (uniform-in-volume-and-cutoff semigroup decay with common `m_* > 0`); conductance/Feshbach inequalities `c^2 <= (A - h)(gamma - h)` are sharp (iff) |
| `2612.00849v1` | Tatsuhiro Misumi | SU(2) lattice YM on `R^2 x T^2` with 't Hooft flux, fixed `N >= 2`, `g_0 -> 0` | Yes, weak-coupling fixed-`N` lattice | All 7 rows of Table 1 (`N = 2,3,4,6,8,12,16`) match `f(+infty)` to `<= 4.4e-9`; threshold root bounds (`>= 14/3`, second eigenvalue `>= 4`, antisymmetric `5 - sqrt(20) > 0`, same-sign `>= 11/3`) verified |
| `2611.39042v1` | Hao Shen | 3D/nD anisotropic lattice YM, arbitrary `beta_{2a-1,2a}`, small `N^2 beta_r <= b_*` | Yes, semi-strong lattice (`m = (1/2) log 2`) | `D_0 = 2 * 48^2 * 81^2 = 30,233,088`, `q_* = 1/(2 D_0) ~ 1.654e-8`, `b_* = -(1/4) log(1 - q_*) ~ 4.135e-9`; anchor inequality `3(2t+1)^3 <= 81^t` tight at `t = 1` |
| `2612.28122v2` | Tsuneo Suzuki | Phenomenological / lattice-MC review (VNABI monopoles, DGL) | No rigorous proof | Explicitly acknowledges Wightman axiom extensions (indefinite metric, non-locality) remain open (`L693-L697`) |

## 1. `arXiv:2612.42170v1` (Xizhe Liu, 29 Dec 2026)

Source inspected: `2612.42170/hamYM_arXiv_v1.tex` (`3,900L`, `216,825B`).

### Verified Identities and Algebra
- **SU(2) adjugate relations (`L1205-L1249`):** `P + adj(P) = tr(P) I_2` (`eq:adj_identity2`), `tr(A) tr(B) = tr(AB) + tr(adj(A) B)` (`eq:adj_identity1`), and the noncommutative product rule `(adj(M_1 M_2))_{alpha,gamma} = sum_beta (adj M_1)_{beta,gamma} (adj M_2)_{alpha,beta}` (`L1233`) all hold over an arbitrary noncommutative ring with zero commutativity assumption. Formalized as `su2_adj_sum`, `su2_adj_trace_product`, and `su2_adj_mul_noncomm`.
- **Linearized single-trace gap matrix `M~^Delta` (`L3055-L3105`):** With `P~_i = P_i + adj(P_i) = O_i I_2` and `cal P_i = [H, P~_i] = [H, O_i] I_2`, the trace-doubling identities `tr(cal P_i^dag cal P_j) = 2 [H, O_i]^dag [H, O_j]` and `tr(P_i^dag cal P_j) = O_i^dag [H, O_j]` match numerically to `<= 1.14e-16` on random complex `2x2` matrices and are proved unconditionally in `su2_single_trace_doubling`.
- **Remark confirmed (`L3105`):** `M~^Delta >= 0` does not imply `M^G >= 0`. Formalized by an explicit positive-diagonal witness (`S = 10 I_2`, `M^G = [[1,2],[2,1]]`, `target = 1`, `M~^Delta = [[9,-2],[-2,9]] > 0`, while `M^G(1,-1) = -2 < 0`) in `mDelta_pd_does_not_imply_mG_psd`.
- **U(1) odd-`E` reduction (`L935-L939`, `L1656-L1721`, `L3309-L3385`):** With `[E_l, U_{l'}] = delta_{ll'} U_{l'}`, `[E_l, U_{lbar'}] = -delta_{ll'} U_{lbar'}`, and `Q(O) = (-1)^k R_op(O)`, odd `k` satisfies `<O> = (1/2) <O - R_op(O)>`, yielding `<W[E_l, Phi]> = (1/2)(n_l(Phi) - n_{lbar}(Phi)) <W[Phi]>` (`eq:U1singleEreduction`). Proved over an abstract noncommutative U(1) link algebra in `u1_single_e_comm`, `u1_single_e_reduction`, `u1_multi_e_shift_k1`, and `u1_multi_e_shift_step`.

### Structural Gap Limitation
- The paper explicitly notes (`L3222-L3224`) that localized closed-path operators yield an `O(1)` weak-coupling plateau rather than tracking the vanishing lattice gap. Theorem `bootstrap_gap_closing_blindness` makes this sharp: for any `0 < delta < target < E2`, a genuine 4-level quantum Hamiltonian `H = diag(0, delta, E2, E3)` with trial mode `O_1|0> = |delta> + b|E2>` and `target^2 < 4 b^2 E2 (E2 - target)` keeps `M^H`, `M^G`, and `M~^Delta` all strictly positive definite even as `delta -> 0+`. Conversely, `mDelta_pure_light_mode_detects` shows a pure light trial vector (`b = 0`) fails `M~^Delta` immediately.

## 2. `arXiv:2612.30552v1` (Arshid Shabir, Dec 2026)

Source inspected: `2612.30552/main.tex` (`28,794L`, `1,767,169B`).

### Scope and Non-Circularity Audit
- The manuscript explicitly labels its main result `Theorem (Conditional reconstruction from uniform cutoff estimates)` (`thm:conditional-main`, `L2395-L2402`) and states verbatim (`L2441`): "The six hypotheses contain the unresolved nonperturbative construction of four-dimensional Yang-Mills theory; the theorem establishes the stated consequence of those hypotheses."
- In particular, `hyp:uvir` (`L2254-L2276`) directly assumes uniform-in-volume-and-cutoff semigroup decay `<v, e^{-t H_a} v> <= C_{a,v} e^{-m_* t}` with a common positive exponent `m_* > 0`, from which `lem:prefactor-gap` (`L2278-L2302`) extracts `spec(H_a) subset {0} union [m_*, infty)`. Thus `thm:conditional-main` packages functional-analytic transfer (`thm:abstract-gap-transfer`, `thm:mosco`) rather than proving the dynamical UV-to-IR gap.
- Secondary hypothesis families (`hyp:ch7-YM-*` at `L9447-L9919`, `hyp:ch9-YM-IMS` / `hyp:ch9-YM-feshbach` / `hyp:ch9-YM-matching` at `L13359-L13759`, and Ch. 10-12 packages) isolate the open 4D Wilson estimates required to discharge `hyp:uvir`.

### Sharpness of the Conductance / Feshbach Matching Inequality
- The single-slice conductance condition (`L719-L720`, `L12403-L12404`, `L13758-L13759`), `A >= h_tau(m)`, `gamma >= h_tau(m)`, `c^2 <= (A - h_tau(m))(gamma - h_tau(m))`, is formalized as an exact iff in `schur_gap_iff`, with explicit failure witness `schur_gap_fails_low_gamma` when eliminated-sector coercivity `gamma < h` drops.
- Corollary `cor:ch9-matching-full-gap` (`L13612-L13626`) is verified algebraically in `feshbach_matching_gap_pos`: for `alpha, gamma > 0`, the smaller characteristic root obeys `m > 0` when `eps^2 < alpha * gamma` and collapses to `m = 0` at `eps^2 = alpha * gamma`.

## 3. `arXiv:2612.00849v1` (Tatsuhiro Misumi, 2 Dec 2026)

Source inspected: `2612.00849/draft_MassGap_v1.tex` (`3,103L`, `426,421B`).

### Scope and Python Cross-Check
- Fixed `N >= 2`, weak coupling `g_0 -> 0` on `R^2 x T^2` with 't Hooft flux (not a continuum limit at fixed physical `L`, not uniform in `N`).
- Independent evaluation of `f(+infty) = gamma_N^2 (6 - 8 s_N + 12 s_N^2)^2` using `s_N = sin^2(pi/(2N))`, `cosh(omega_0) = 1 + 2 s_N`, `sinh(omega_0) = 2 sqrt(s_N (1 + s_N))`, and `gamma_N = [8 (N sinh omega_0)^{3/2}]^{-1}` reproduces all 7 rows of Table 1 (`L309-L315`) to rounding precision:
  - `N = 2`: `0.00939698` (diff `2.96e-9`)
  - `N = 3`: `0.00934283` (diff `3.23e-10`)
  - `N = 4`: `0.01147405` (diff `4.42e-9`)
  - `N = 6`: `0.01440801` (diff `3.83e-9`)
  - `N = 8`: `0.01585377` (diff `2.59e-9`)
  - `N = 12`: `0.01705878` (diff `3.10e-9`)
  - `N = 16`: `0.01751870` (diff `2.42e-9`)
- Note: `omega_0 = 2 arcsinh[sin(pi/(2N))]` (`cosh(omega_0) = 1 + 2 sin^2(pi/(2N))`, abstract `L43`) reflects the fractional lowest compact momentum `pi/N` induced by the 't Hooft flux; `N` is the number of sites along each compact direction of `T^2` in pure `SU(2)` lattice gauge theory.

### Formalized Threshold-Matrix Lemmas (`lem:thresholdmatrix`, `L1808-L1828`)
- `misumi_light_diag_min`: `6 - 8s + 12s^2 >= 14/3` for all `s`, sharp at `s = 1/3`.
- `misumi_threshold_root_and_gap`: any root `[[a, -2], [-2, b]]` with `a, b >= 0`, `ab = 4` satisfies `a > 0`, `b > 0`, and second eigenvalue `a + b >= 4`.
- `misumi_competing_blocks_pos`: for `0 <= s <= 1/2`, `6 - 4 s^2 >= 5`, `(6 - 4 s^2)^2 > 64 s^2 + 4` (confirming `5 - sqrt(20) > 0`), and `x >= 14/3 => x - 4 s^2 >= 11/3`.

## 4. `arXiv:2611.39042v1` (Hao Shen, 1 Dec 2026)

Source inspected: `2611.39042/3d-one-beta.tex` (`2,162L`, `97,360B`).

### Scope and Verified Constants
- `theo:main` (`L278-L300`) proves uniform exponential decay `|Cov(W_p, W_{p'})| <= C N^2 e^{-m d(p,p')}` with `m = (1/2) log 2` for 3D lattice Yang-Mills at arbitrary `beta_{12} < infty` and `N^2 max(beta_{13}, beta_{23}) <= b_*`, uniform in `N`, `beta_{12}`, and box size `Lambda`. Extended to `n >= 4` (`theo:high-dim`, `L320-L337`), Gibbs uniqueness (`theo:gibbs-uniqueness`, `L1481`), and staggered 3D vertical couplings (`theo:3D-ring`, `L425`).
- Domination bound (`eq:dom`, `L591-L594`): `q = 1 - exp(-4 N^2 max_r beta_r)`, independent of `beta_{12}`.
- Vertex-sharing plaquette degree (`lem:count-A`, `L1215-L1224`): each vertex touches at most 12 unit squares, each square has 4 vertices, giving degree at most `44 <= 48` (valid conservative bound).
- Explicit constants (`lem:count-A-chain`, `L1226-L1256`; proof `L1266-L1280`): `D_0 = 2 * 48^2 * 81^2 = 30,233,088`, `q_* = 1 / (2 D_0) ~ 1.653817e-8`, `b_* = -(1/4) log(1 - q_*) ~ 4.134543e-9`.
- Formalized unconditionally over `Nat`/`Rat`: `shen_anchor_bound` (`3(2t+1)^3 <= 81^t` for `t >= 1`, tight at `t = 1`), `shen_chain_count_bound` (general `List Nat` bound `<= D_0^n`), and `shen_geom_tail_bound` (exact `4 q_*^{-2} 2^{-N_0}` decay factor).

## 5. `arXiv:2612.28122v2` (Tsuneo Suzuki)

Source inspected: `2612.28122/YM-MassGap.tex` (`710L`, `68,889B`).

- Compact review of Abelian monopole condensation induced by violation of the non-Abelian Bianchi identity (VNABI), Dual Ginzburg-Landau (DGL) effective models, and `48^4` SU(2) inverse Monte-Carlo block-spin scaling (`beta = 3.0..3.9`, `n = 1..12`).
- Does not claim a mathematical proof of the Yang-Mills mass gap; `Section 9 (Summary and Remarks)` (`L693-L697`) explicitly flags that extending Wightman axioms to handle indefinite metric, non-locality, and distributional VNABI fields remains open.
