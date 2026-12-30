> **Support open foundational research:** [Sponsor `@staccDOTsol` on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Yang-Mills December 2026 Mass-Gap Audit & Lean 4.37.1 Formalization

Standalone zero-import Lean `4.37.1` companion to a technical audit of five December 2026 arXiv preprints on the Yang-Mills mass-gap problem:

1. Xizhe Liu, *Bootstrapping Lattice Yang-Mills Theory in Hamiltonian Formalism*, `arXiv:2612.42170v1` (29 Dec 2026).
2. Arshid Shabir, *Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory*, `arXiv:2612.30552v1` (Dec 2026).
3. Tatsuhiro Misumi, *Glueball bound state and mass gap at weak coupling in SU(2) lattice gauge theory on R^2 x T^2 with 't Hooft flux*, `arXiv:2612.00849v1` (2 Dec 2026).
4. Hao Shen, *Anisotropic lattice Yang-Mills: mass gap at semi-strong couplings*, `arXiv:2611.39042v1` (1 Dec 2026).
5. Tsuneo Suzuki, *The Yang-Mills Mass Gap and Violation of Non-Abelian Bianchi Identity*, `arXiv:2612.28122v2` (review note; phenomenological / lattice-MC summary).

## Honest Scope

This repository does **not** claim to solve the Clay Millennium 4D continuum Yang-Mills Existence and Mass Gap problem. None of the five audited preprints claims an unconditional solution either. Every Lean theorem here is an unconditional algebraic, spectral-moment, matrix, or combinatorial statement verified in zero-import Lean `4.37.1` (`-DautoImplicit=false`), with explicit non-vacuous inhabitation witnesses for every abstract algebraic interface.

Full line-cited audit notes and Python cross-checks (including exact `<= 4.4e-9` reproduction of all 7 rows of Table 1 in `arXiv:2612.00849v1`) live in [`YM_DEC2026_AUDIT.md`](YM_DEC2026_AUDIT.md).

## Contents

- `YMBootstrapGapObstruction.lean` (`1,619` lines, `79,990` bytes, `0` imports, `0` `set_option`, `0` `sorry`/`admit`/`native_decide`/`bv_decide`/`axiom` in code)
- `YM_DEC2026_AUDIT.md` (`82` lines, `10,214` bytes)
- `CHANGELOG.md`
- `LICENSE` (MIT)
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Theorems Verified (`24/24`, Lean `4.37.1 -DautoImplicit=false`)

| Section | Theorems | Axiom Footprint |
|---|---|---|
| 1. Hamiltonian Bootstrap Gap Duality & Blindness (`2612.42170v1`) | `linGapQuad_nonneg_of_gap`, `linGap_upper_bound_witness`, `mDelta_pd_does_not_imply_mG_psd`, `bootstrap_gap_closing_blindness`, `mDelta_pure_light_mode_detects` | `[propext, Classical.choice, Quot.sound]` |
| 2. Noncommutative SU(2) Adjugate Single-Trace Reduction (`2612.42170v1`) | `su2_adj_sum`, `su2_adj_trace_product`, `su2_adj_mul_noncomm`, `su2_single_trace_doubling` | **Zero axioms** (`4/4`) |
| 3. Exact U(1) Odd-`E` Reduction Algebra (`2612.42170v1`) | `u1_single_e_comm` (`[propext]`), `u1_single_e_reduction`, `u1_multi_e_shift_k1`, `u1_multi_e_shift_step` | `[propext]` / std-3 |
| 4. Conductance / Feshbach Schur-Complement Persistence (`2612.30552v1`) | `schur_gap_iff`, `schur_gap_fails_low_gamma`, `feshbach_matching_gap_pos` | `[propext, Classical.choice, Quot.sound]` |
| 5. SU(2) Glueball Threshold-Matrix Bounds (`2612.00849v1`) | `misumi_light_diag_min`, `misumi_threshold_root_and_gap`, `misumi_competing_blocks_pos` | `[propext, Classical.choice, Quot.sound]` |
| 6. 3D Anisotropic Box-Chain Counting & Tail Bounds (`2611.39042v1`) | `shen_anchor_bound`, `shen_chain_count_bound`, `shen_geom_tail_bound` | `[propext, Classical.choice, Quot.sound]` |
| 7. Non-Vacuity / Inhabitation Witnesses | `starRing_noncomm_inhabited` (`Mat2 Int`), `u1Alg_fock_nontrivial` (infinite-dimensional Kogut-Susskind lattice algebra for all `l : Nat`) | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
lean -DautoImplicit=false YMBootstrapGapObstruction.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Author & License

Jarett Dunn (`@staccoverflow`). Licensed under the [MIT License](LICENSE).
