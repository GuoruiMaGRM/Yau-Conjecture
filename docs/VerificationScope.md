# Verification scope

The target is vanishing of homogeneous derivations of negative degree. Run
`lake exe cache get`, `lake build`, then `lake env lean Audit.lean` using the
committed toolchain and manifest. Inspect both the theorem types and the
axiom lists. The stratum theorem is a parameter of the implication, so
`#print axioms` alone cannot identify it.

* `Yau.yau_conjecture_of_agv148` takes the stratum theorem in dimensions
  at least two and concludes vanishing for the graded polynomial Milnor
  algebra. The proof goes through the local statement of Lemma 3.4.
* `Yau.yau_analytic_moduli_of_agv148` transports that result to the quotient
  of convergent series by the extended Tjurina ideal. Its grading is the
  image of the polynomial grading under the canonical comparison. The input
  polynomial has positive integer weights and positive weighted degree.
  Rational weights and polynomiality of homogeneous series are handled
  separately in `Final/Rational.lean` and `Appendix/EulerModuli.lean`.
* `Yau.AGVTheorem148For` uses a monomial basis, a nearby isolated critical
  point with critical value zero, and equality of local Milnor numbers.
  `varchenkoTheoremFor_of_AGV` uses the forward implication. The reverse
  inclusion and the cases of zero and one variable have separate proofs.

## Auxiliary results

The formal proof uses special cases of some statements in the article.
In particular, `Setup.hessY_det_ne_zero` treats the selected polynomial
Hessian under the setup and weight assumptions. The general analytic-germ
version of Lemma 3.1 is outside this statement. For Lemma 3.3,
`squareDeformation_hyp` treats the low-weight polynomial deformation using
regular sequences and homogenization. It does not establish the general
analytic multiplicity argument or the entire family assertion for arbitrary
analytic germs.

For Lemma 4.1, `orbit_of_coordinate_nilpotence` works in a polynomial
presentation. It allows nonhomogeneous derivations, arbitrary homogeneous
equations of sufficiently high degree, and coordinate iterates that vanish
modulo a stable ideal. It takes the common-zero condition explicitly and
concludes radical membership of each coordinate derivative. The application
`Setup.orbit` uses the partial derivatives and no extra relations. Passing
from an abstract graded algebra to such a presentation, and deducing the
common-zero condition from finite dimensionality in that generality, are
not part of this lemma.

Accordingly the formalization concerns the main implication under the AGV
hypothesis and the auxiliary results used in that proof. The unrestricted
claim that every statement in the article has been formalized exceeds its
scope.
