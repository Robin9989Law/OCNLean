# OCNLean: Lean 4 Formalization of OCN

This repository contains the Lean 4 formalization accompanying the paper

> **Quantale-Valued Trust and Evidential Uncertainty in Open Context Networks: A Compositional Semantics for Evidence-Structured RAG**

It formalizes the definitions, quantale instantiations, projection maps, Galois connections, propagation fixed-point theory, composition and gating results, and the running Marie Curie example.

## Build

Requires Lean 4 (`leanprover/lean4:v4.20.0`).

```bash
lake build
```

The project depends on [mathlib4](https://github.com/leanprover-community/mathlib4) at tag `v4.20.0`. Running `lake update` fetches the dependency if it is not already present.

## Correspondence with the paper

| Paper section | Lean file | Main definitions / theorems |
|---|---|---|
| §3.1–3.2 | `OCNLean/Quantale/Basic.lean` | `Quantale`, `left_distrib_sSup`, `mul_right_mono` |
| §3.3 | `OCNLean/Quantale/Instances.lean` | Boolean, Gödel/fuzzy, and probabilistic product quantales |
| §4 | `OCNLean/Uncertainty/Opinion.lean` | `SubjectiveOpinion`, `paperConsensus`, `projected_mem_Icc` |
| §4 | `OCNLean/OCN/Basic.lean` | OCN structure, paths, `pathTrust` |
| §4 | `OCNLean/OCN/Propagation.lean` | `PhiPos`/`PhiNeg`, `PhiPos_iter_eq_paths`, `lfp_PhiPos_eq_supp_le_N` |
| §5 | `OCNLean/Uncertainty/Projection.lean` | `Projection`, `compError_lax`, `bool_not_lax_monoidal` |
| §5 | `OCNLean/Uncertainty/Galois.lean` | `psi_galois_*`, `*_right_adjoint_unique` |
| §6 | `OCNLean/Uncertainty/Tightness.lean` | `projPi_tightness` |
| §6 | `OCNLean/Uncertainty/Impossibility.lean` | `projPi_not_strict_monoidal` |
| §6 | `OCNLean/Uncertainty/DSBound.lean` | `algConflict_ge_belief_product`, `dsConflict_ge_belief_product`, comparison lemmas |
| §7 | `OCNLean/Composition/Gating.lean` | `composition_lower_bound`, `gating`, `admissibility_boolean`, `admissibility_godel` |
| §8 | `OCNLean/Examples/MarieCurie.lean` | Marie Curie network, support lemmas for all six propositions |

## Status

- `lake build` succeeds with no `sorry` or `admit` remaining in `OCNLean/`.
- All major theorem statements in the paper are formalized in Lean.
- Items intentionally left outside the current formalization (e.g. full path-level subjective-logic consensus fusion for `uncprop`, general non-identical-opinion composition-error bound, DS/Yager operators, category-theoretic associativity reproofs) are documented in the paper's Discussion and Limitations section.

## License

MIT License — see `LICENSE`.

## Citation

If you use this formalization, please cite the accompanying paper.
