# Artifact Overview

## What is included

This artifact provides a machine-checkable version of the algebraic framework described in the paper. It contains:

1. **Quantale definitions and instances** (`OCNLean/Quantale/`)
   - `Quantale` class: complete lattice + commutative unital tensor + right residuation, with `1 = ⊤`.
   - Boolean, Gödel/fuzzy, and probabilistic product quantales over `UnitInterval`.

2. **Subjective opinions and consensus** (`OCNLean/Uncertainty/Opinion.lean`)
   - Definition of subjective-logic opinions `(b, d, u, a)` with `b + d + u = 1`.
   - The paper's belief-constraint consensus operator `paperConsensus`.
   - Projected probability `projected o = o.b + o.a * o.u`.

3. **OCN structure and propagation** (`OCNLean/OCN/`)
   - Edge-labeled open evidence networks.
   - Path trust and positive/negative support operators `PhiPos`/`PhiNeg`.
   - Fixed-point characterization: `lfp_PhiPos_eq_supp_le_N`.

4. **Projection maps and structural results** (`OCNLean/Uncertainty/`)
   - `Projection` class with monotonicity and bottom/top preservation.
   - Gödel, probabilistic, and Boolean projection instances.
   - `compError_lax`: composition error witnesses the lax inequality.
   - Galois connections `psi_galois_Godel`, `psi_galois_Probabilistic`, `psi_galois_Boolean`.
   - Uniqueness of the right adjoint for each order.
   - `projPi_tightness`: asymptotic tightness of the probabilistic composition-error bound.
   - `projPi_not_strict_monoidal`: impossibility result.
   - Dempster–Shafer conflict comparison lemmas.

5. **Composition and gating** (`OCNLean/Composition/Gating.lean`)
   - OCN interface composition.
   - `composition_lower_bound`.
   - `gating`: soundness of the `Gen` predicate.
   - `admissibility_boolean` / `admissibility_godel`.

6. **Marie Curie case study** (`OCNLean/Examples/MarieCurie.lean`)
   - Network topology matching Figure 4 of the paper.
   - Computed support values `marie_supp_P1_*` … `marie_supp_P6_*` for fuzzy and probabilistic instantiations.
   - Ambiguity lemmas for `p5`.

## How to verify

```bash
cd 证明                # or the cloned artifact directory
lake build            # builds the whole project
```

To check for unproved `sorry`s:

```bash
grep -R "sorry\|admit" OCNLean/
```

Expected result: no matches.

## Reproducibility notes

- The proof uses the same definitions as the paper; identifiers in comments point to paper section numbers.
- Random seeds are not used; results are deterministic.
- Build time is dominated by mathlib compilation on first run; subsequent runs are incremental.

## Formalization boundaries

The following items are discussed in the paper but not fully reproved from scratch in Lean:

- General probabilistic composition-error bound for non-identical opinions (only the equal-base-rate zero-disbelief case and asymptotic tightness are formalized).
- Full path-level subjective-logic consensus fusion for propagated uncertainty; the current `uncprop` uses the minimum uncertainty over direct positive edges.
- Dempster–Shafer and Yager combination rules as separate operators.
- Re-proof of decorated-cospan associativity/identity laws; these are inherited from the standard construction.
- Network-extension safety beyond the monotonicity results already established.

These boundaries are documented in the paper's Discussion and Limitations section.
