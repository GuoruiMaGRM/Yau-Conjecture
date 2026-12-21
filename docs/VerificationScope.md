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

The [manuscript index](ManuscriptProofMap.md) lists the proof ranges and
identifies changes in the arguments. In particular, the proof of the
deformation criterion uses `Joint.versality` for the entire linear family,
then differentiates the joint identity via `eventually_deriv_formula`.

Names below are relative to the namespace `Yau`.

| Part | Declarations |
| --- | --- |
| Graded splitting, elimination of quadratic terms | `graded_splitting`, `Setup.cubic`, `splitting_critical` |
| Lifts, potentials and the minimal degree argument | `Setup.full_lift`, `Setup.potential_bijection`, `potential_linear`, `stable_potential`, `Setup.minimum_full` |
| Quadratic blocks and square exclusion | `Germ.lemma31`, `Pencil.invertible_member`, `Germ.det_initial`, `Setup.hessY_det_ne_zero`, `Setup.square` |
| Appendix on multiplicities | `Samuel.hilbert_polynomial`, `Samuel.mult_spec`, `Samuel.hilbert_samuel_associativity`, `Samuel.parameter_multiplicity` |
| Lemma 3.3, comparison | `Germ.isolated_finite`, `AnalyticDivision.analytic_quotient_cm`, `Samuel.parameter_comparison`, `Germ.compare_jac`, `AnalyticDivision.compare_analytic`, `Germ.analytic_pert` |
| Square families | `Germ.analytic_square`, `Germ.analytic_family`, `Germ.geometric_family` |
| Passage through the local deformation lemma | `lemma34_of_agv148`, `Germ.square_of_agv148`, `Germ.radical_of_agv148` |
| Orbit and reduced quotient | `graded_orbit`, `Setup.quotient_reduced` |
| Graded decomposition | `Components.finite_decomposition` |
| Local comparisons and relations | `local_milnor`, `milnorAlgebraEquivAnalytic_mk`, `syzygy`, `syzygy_unique`, `derivation_mem_maximalIdeal` |

## Lemma 2.1

`graded_splitting` selects a variable of maximum weight when some weight
exceeds half the degree. Once all weights are at most half the degree,
`Half.det_ne` rules out a kernel vector using the critical locus.
`Half.removal` substitutes the solution of the linear gradient equations
for the entire half-weight block. The retraction gives a graded isomorphism.
`Half.automorphism` and `Half.complete` verify the coordinate translation
and completed square identity separately. The matrix has identity entries
on the complementary diagonal, so the empty block needs no exception.

## Lemma 3.1

`Mixed.lemma31` takes a polynomial in Y with coefficients in the
convergent series ring in z. Its hypotheses are the ordinary Y-degree
bound, membership in the cube of the kernel of evaluation at the origin,
and nonvanishing of the joint differential on a punctured neighborhood.
The cubic condition already enforces criticality at zero. The proof
derives the block hypotheses below from the input polynomial, identifies
the formal Hessian with the image of its convergent Hessian, and proves
that a convergent column giving a constant polynomial relation is zero.

`Germ.represents` specifies the Taylor coefficients in the first block of
variables, for each nearby value of the second block. They are polynomials of
degree at most two in the second block, with symmetric quadratic part.
`Germ.cubicBlocks` expresses the absence of terms of total degree below three.
`Germ.isolatedPair` uses both partial Fréchet derivatives on a neighborhood.
The entry point `Germ.lemma31_of_degree` starts with the Taylor coefficients
in the first block given as polynomials of degree at most two in the second.
It constructs H, L and c by differentiation and reconstructs each polynomial
by Taylor expansion. It tests independence of the gradient pairing on constant
vectors, including the coordinate vectors. The matrices use formal series,
so no convergence of the extracted coefficients is needed for the conclusion.

`Germ.lemma31` derives the gradient equations on the slice. The pencil proof
maximizes matrix rank over the linear system. It then restricts the
symmetric form to a complement of the kernel and proves that the Gram
matrix of this restriction is nonsingular. It extracts the linear determinant coefficient by factoring
out the parameter from the last row and evaluating the remaining determinant
at zero. The degree-q term of the series determinant is checked coefficient by
coefficient. The result includes the vanishing of the vector in a relation
independent of the second block. The weighted polynomial application
`Setup.hessY_det_ne_zero` uses the same `Germ.hessian_by_rank` on the selected
submatrix, after computing the slice by polynomial Taylor expansion.

## Lemma 3.3 and the appendix

In a Noetherian ring, for a finite-colength ideal Q and an upper bound r
on prime coheights, `Samuel.mult Q I r` uses the limit of
r! times length(R/(I + Q^n)) divided by n^r. The existence proof includes
eventual polynomiality and a degree bound. The associativity formula sums over
minimal primes of coheight r. The weights are lengths of the local rings
at those primes. For I = P the Hilbert function computes the quotient
component directly in R. No choice of multiplicities or component weights
is required from the caller.

`Samuel.cm_parameter` takes a witness of depth at least n and n elements
generating a maximal-primary ideal. It proves finite length, the parameter
formula and associativity. The depth witness may be any regular sequence
of length n contained in the maximal ideal. The proof establishes regularity
of the specified parameters in every order.

For regular parameters, `Samuel.Koszul.complex` adjoins each element by
a mapping cone. The augmented complex is exact by induction on the list.
Degree zero homology is linearly equivalent to the quotient by the
parameter ideal, and positive homology is zero. The computation of the
Euler characteristic agrees with the normalized limit obtained by
counting powers of Q. This proves the regular case used here. The
Euler-characteristic formula for arbitrary modules is outside this scope.
`Germ.compare_jac` passes to the quotient by the unchanged derivatives.
The other two tuples coincide modulo every minimal prime. The comparison
uses associativity twice and the regular parameter formula twice.

`Germ.Parameter.relative_radical` identifies the radicals in the joint
convergent series ring in x and t. Under finite colength,
`Germ.Parameter.relative_zero_section` identifies that radical with the
radical of the ideal generated by the spatial coordinates.

For convergent series, `AnalyticDivision.noetherian` uses division by
initial monomials. The coordinate sequence is regular, the dimension is
the number of variables, and `AnalyticDivision.analytic_quotient_cm`
computes the dimension and supplies a regular sequence of that length in
the quotient by the unchanged derivatives. The length comparison in
`AnalyticDivision.compare_analytic` takes place in the convergent ring.

`Germ.isolated_finite` starts from punctured-neighborhood isolation.
The proof tests zeros along sequences tending to the origin along an
ultrafilter. In positive dimension, a nonzero restriction to the first
axis gives a distinguished polynomial by division. A common root for
the contracted equations lifts to one for the original equations, and
the lifted coordinate tends to zero. Induction on the number of variables
puts each coordinate into the radical. Finite colength follows in the
Noetherian local ring. This argument is independent of homogeneity.

`Germ.geometric_family` uses this implication to compare Milnor numbers
for every complex parameter. `Germ.geometric_zero_section` applies the
same implication to the joint radical statement above.

## Other scope notes

* Lemma 4.1 uses a graded algebra with homogeneous generators. The conclusion
  says that the image of every derivative in the reduced quotient is zero.
  The proof derives the needed vanishing condition from finite dimensionality.
  The main proof descends to the selected quotient and uses `abstract_orbit`
  with its homogeneous projections. See [proof details](SemanticAudit.md).

The audit concerns the stated implications. It does not certify a line-by-line
translation of the manuscript or the identification of the textbook's
wording with its Lean formulation.
