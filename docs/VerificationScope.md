# Verification scope

Run these commands at the repository root with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Read the printed types as well as the axiom lists. A theorem parameter does
not appear in the output of `#print axioms`.

## Main implication

`Yau.Germ.yau_rational_germ_of_agv148` takes an analytic representative
at zero, positive rational weights and weighted degree, coefficientwise
homogeneity of its Taylor expansion, and an isolated critical point in the
punctured-neighborhood sense. A complex derivation of the convergent-series
Tjurina quotient that shifts all rational graded components by a fixed
negative degree vanishes. The components are images of the homogeneous
polynomials. The proof clears denominators of the weights, the degree of
the series and the shift together. The integral version is
`Yau.Germ.yau_germ_of_agv148`. Neither entry point takes finite dimensionality
of the quotient as an extra hypothesis.

The external mathematical input is the explicit parameter
`∀ m, 2 ≤ m → Yau.AGVTheorem148For m`. Inspect the definition in
[AGV148.lean](../RequestProject/Yau/Final/AGV148.lean). This is the
neighborhood formulation of the zero-critical-value, constant-Milnor-number
stratum for a monomial basis. The critical point may move. The reverse
inclusion and the dimensions zero and one have Lean proofs. The forward
inclusion for higher dimensions remains the textbook input.

## Proof map

Names below are relative to the namespace `Yau`.

| Part | Declarations |
| --- | --- |
| Graded splitting, elimination of quadratic terms | `graded_splitting`, `Setup.cubic`, `splitting_critical` |
| Lifts, potentials and the minimal degree argument | `Setup.full_lift`, `Setup.potential_bijection`, `potential_linear`, `stable_potential`, `Setup.minimum_full` |
| Quadratic blocks and square exclusion | `Germ.quadratic_presentation`, `Setup.hessY_det_ne_zero`, `Setup.square` |
| Square families | `Germ.analytic_square`, `Germ.analytic_family`, `Germ.geometric_family` |
| Passage through the local deformation lemma | `lemma34_of_agv148`, `Germ.square_of_agv148`, `Germ.radical_of_agv148` |
| Orbit and reduced quotient | `graded_orbit`, `Setup.quotient_reduced` |
| Graded decomposition | `Components.finite_decomposition` |
| Local comparisons and relations | `local_milnor`, `milnorAlgebraEquivAnalytic_mk`, `syzygy`, `syzygy_unique`, `derivation_mem_maximalIdeal` |

## Differences from the article

* Lemma 3.1 takes the displayed symmetric quadratic presentation as input.
  Its hypotheses specify the necessary vanishing coefficients and isolation
  of the gradient equations on the slice where the first block is zero.
  The coefficient ring allows formal series. The statement does not parse
  an arbitrary analytic function into those blocks.
* Lemma 3.3 uses regular sequences in formal power series, finite truncation
  and a length comparison for commuting operators differing by a nilpotent.
  This gives a separate proof of the needed equalities, without formalizing
  the general Hilbert–Samuel associativity formula quoted in the appendix.
  The geometric version proves constancy of both the local Milnor number
  and the extended length, and a common neighborhood for all parameters.
  It does not prove the general analytic Nullstellensatz or independently
  deduce finite colength from geometric isolation for arbitrary germs.
  In the weighted homogeneous application finite colength is proved before
  applying the finite-dimensional family theorem.
* Lemma 4.1 uses a graded algebra with homogeneous generators. The conclusion
  says that the image of every derivative in the reduced quotient is zero.
  The proof derives the needed vanishing condition from finite dimensionality.
  The main proof may use specialized polynomial versions of auxiliary results.

The audit concerns the stated implications. It does not certify a line-by-line
translation of the manuscript or the identification of the textbook's
wording with its Lean formulation.
