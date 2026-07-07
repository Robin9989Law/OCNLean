/-
# OCNLean: Open Context Networks in Lean 4

This library formalizes the quantale-valued Open Context Network (OCN) framework
described in the paper.  The main modules are:

* `OCNLean.Quantale.Basic` and `OCNLean.Quantale.Instances`: quantales and the
  Boolean, Gödel, and probabilistic product instances.
* `OCNLean.Uncertainty.*`: subjective opinions, projections, and the
  information-order / Galois-connection results.
* `OCNLean.OCN.*`: OCN definitions, trust propagation, and the Kleene/path
  correspondence.
* `OCNLean.Composition.Gating`: OCN composition and the admissible generation
  set `Gen`.
* `OCNLean.Examples.MarieCurie`: the running case study from Section 8.

This root module imports all of the above.
-/
