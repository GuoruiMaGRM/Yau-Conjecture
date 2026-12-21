# Manuscript proof index

The line numbers refer to the author's JDG source `Yau_JDG.tex` with SHA-256
`e7e4a6e94a70cd834637e2253d3c3a209da243ba9e09239da5812476dab82037`.
They include the delimiters of all 17 proof environments. Names are relative
to `Yau`. A row identifies the closest Lean statements. A shared range does
not assert that every intermediate assertion has its own proof term.

| TeX lines | Argument | Lean location and scope |
|---|---|---|
| 126–144 | Remove a variable above half the degree and its partner | `pair_removal`, `graded_splitting`. The coordinate substitutions are implemented by elementary changes. |
| 145–157 | Remove the half-degree block | `Half.det_ne`, `Half.no_low_terms`, `Half.inverse_shift`, `Half.automorphism`, `Half.complete`, `Half.removal`. The induction uses the simultaneous retraction. The translation and the square identity are checked separately. |
| 158–160 | Cubic remainder, strict weight bound | `Setup.cubic`, `splitting_critical` |
| 182–188 | The potential of a lift belongs to the required space | `Setup.full_lift`, `Setup.potential_bijection` |
| 189–194 | Inverse and linearity | `Setup.potential_bijection`, `potential_linear`, `syzygy_unique` |
| 200–206 | Differentiate the potential again | `stable_potential` |
| 216–220 | Choose the smallest degree | `Setup.minimum_full` |
| 232–238 | Cubic vanishing and the critical slice | `Germ.vanish_of_cubic`, `Germ.cubic_jets`, `Germ.lemma31`. `Mixed.order`, `Mixed.cubic`, `Mixed.taylor` derive the block conditions from a polynomial in Y over the convergent series ring in z. |
| 239–240 | Maximal rank and kernel complement | `Pencil.nonsingular_part`, `Pencil.invertible_member` |
| 241–249 | Augmented minor and its first coefficient | `Pencil.factor_row`, `Pencil.first_coefficient`, `Pencil.kernel_quad`. The linear coefficient is obtained by extracting a factor of the pencil parameter. |
| 250–253 | Common zero and the initial determinant | `Pencil.invertible_member`, `Germ.det_initial`, `Germ.hessian_by_rank` |
| 254–255 | Independence of the second block forces vanishing | `Germ.lemma31`, `Germ.lemma31_of_degree`. `Mixed.lemma31` proves the conclusion over the convergent coefficient ring. `Mixed.independent` differentiates the constant relation and uses the integral-domain matrix criterion. |
| 261–273 | Restrict indices by weights | `Setup.square` |
| 274–279 | At most two heavy variables per monomial and Hessian exclusion | `Setup.hessY_det_ne_zero`, `Setup.square` |
| 291–292 | Finite colength, regular gradient, quotient by unchanged derivatives | `Germ.isolated_finite`, `AnalyticDivision.depth`, `Samuel.regular_parameters`, `AnalyticDivision.analytic_quotient_cm`, `Germ.descend`. |
| 293–299 | Parameter ideals and equality after reduction | `Germ.same_radical`, `Germ.compare_jac`, `Samuel.regular_parameters` |
| 300–309 | Compare lengths using minimal primes | `Samuel.parameter_comparison`, `Samuel.hilbert_samuel_associativity`, `Samuel.parameter_multiplicity` |
| 310–311 | Gradient and constancy for each parameter | `Germ.analytic_pert`, `Germ.analytic_family`, `Germ.geometric_family`. |
| 312–313 | Relative radical, critical set and value | `Germ.Parameter.relative_radical`, `Germ.geometric_zero_section`, `Germ.geometric_family` |
| 327–339 | One variable | `agvTheorem148_one_variable`, `lemma34_of_agv148`. The one-variable stratum statement is proved separately. |
| 340–356 | Monomial basis and parameter weights | `exists_monomialBasis_first`, `miniversalDeformation`, `AGVTheorem148For`. The sign condition is encoded by comparison of the two degrees. |
| 357–363 | Constant Milnor number stratum | External input in dimension at least two, `AGVTheorem148For` |
| 364–370 | Right equivalence | `Joint.powers`, `Joint.factor`, `Joint.correction`, `Joint.versality`. These produce a jointly analytic family fixing the central slice. |
| 371–378 | Transport the critical point and local Milnor number | `isIsolatedCriticalPointAt_of_comp`, `localMilnorNumber_comp`, `corollary35_fixed_origin_of_varchenkoTheoremFor` |
| 379–391 | First derivative and weight component | `eventually_deriv_formula`, `Paper.tangent`, `Paper.extract`, `corollary35_fixed_origin_of_varchenkoTheoremFor`, `lemma34_of_agv148`. Differentiate the joint identity and project to weight e. |
| 403–411 | Split indices at the weight of a | `Germ.square_of_agv148`. The set-indexed family allows empty blocks. |
| 412–420 | Transfer the radical relation and apply the two lemmas | `Germ.square_of_agv148` |
| 438–444 | Small-weight contradiction | `Setup.square`, `Setup.radical` |
| 445–456 | Large weights, Hessian and radical | `Setup.hessY_det_ne_zero`, `Block.radical_large`, `LinearSystem.quotient`, `Setup.radical` |
| 460–467 | Polynomial exponential and common zeros | `iterate_leibniz`, `Orbit.exponential`, `orbit_coeff` |
| 478–484 | Nilradical and reduction | `Orbit.flowEquiv`, `Orbit.scalar_vandermonde`, `Orbit.reduced_coefficients`, `Orbit.preserves`, `Orbit.descends`, `graded_orbit_reduced` |
| 485–490 | Nonconstant orbit | `abstract_orbit`, `orbit_of_coordinate_nilpotence` |
| 491–502 | Rescaling and first nonzero limiting coordinate | `orbit_of_coordinate_nilpotence` |
| 503–519 | Vanishing of the rescaled equations | `scaled_character`, `extend_character`, `orbit_of_coordinate_nilpotence`, `finite_graded_bound`, `quotient_coordinate_powers` |
| 531–543 | Stability of the selected ideal and the first derivative | `Setup.quotient_reduced` and its polynomial lemmas |
| 544–553 | Second derivative | `Setup.quotient_reduced` |
| 554–563 | Apply the orbit argument | `Setup.selected_constants`, `selected_equations`, `selected_double_quotient`, `Setup.selected_orbit`, `abstract_orbit`. |
| 567–571 | Clear denominators, split variables | `Germ.yau_rational_germ_of_agv148`, `graded_splitting` |
| 572–581 | Choose a derivation and a moved coordinate | `Setup.minimum_full`, `Setup.no_neg_derivation` |
| 582–589 | Reduced quotient and contradiction | `Setup.quotient_reduced`, `Setup.radical`, `Setup.no_neg_derivation` |
| 592 | Decompose derivations | `Components.finite_decomposition` |
| 598–603 | Local lengths, depth, regularity | `Samuel.length_finrank`, `Samuel.local_poly`, `AnalyticDivision.dimension`, `Samuel.regular_parameters`, `Samuel.quotient_cm`, `mem_of_algebraMap_mem`, `homogeneous_localization_injective`, `isWeaklyRegular_of_finite_quotient`. |
| 604–610 | Length and multiplicity | `Samuel.Koszul.acyclic`, `Samuel.Koszul.H0`, `Samuel.Koszul.positive`, `Samuel.parameter_multiplicity`. The Euler formula is for regular systems. |
| 611–617 | Associativity | `Samuel.hilbert_samuel_associativity`, `Samuel.cm_parameter`. The local weight is the length over the localization at the prime. |
| 626–632 | Scaling a critical point | `critical_eq_zero_of_isolated`, `radical_jacobianIdeal_eq_idealOfVars` |
| 633–634 | Polynomial representatives | `Paper.box_power`, `Paper.jet_surj`. The ordinary jet is compared to a rectangular truncation by `Paper.jet_surj` using `mem_of_coeff_box`. |
| 635–640 | Injectivity and comparison | `Paper.part_coeff`, `Paper.extract`, `Paper.weighted_inj`, `Paper.lemmaA1`, `Paper.analyticEquiv_mk` |
| 642–649 | Extension to homogeneous generators | `Paper.weighted_inj` allows arbitrary finite families of homogeneous generators and requires no finite-colength assumption. |
| 654–660 | Degree bound on relations | `syzygy` |
| 661–662 | Uniqueness | `syzygy_unique` |
| 668–676 | Maximal ideal preserved by derivations | `derivation_mem_maximalIdeal` |
| 687–691 | Lift and intertwining | `lift_of_deg`, `Setup.local_at_origin`, `Setup.origin_coefficients`, `Setup.full_lift` |
| 692–693 | Local nilpotence | `Setup.full_lift` |

## Scope of the comparison

For Lemma 3.3, the auxiliary proof of finite colength uses analytic
division and projection in `AnalyticZero.prepare`, `AnalyticZero.project`
and `AnalyticZero.isolated_radical`. The length computation takes place
in the convergent local ring via `AnalyticDivision.compare_analytic`.

In Lemma 3.4, `Joint.versality` treats the specific linear deformation.
Scaling extends the critical-locus condition over the whole parameter
line. Uniform coordinate powers in the spatial Jacobian ideal allow a
single analytic inverse function argument with the parameter retained.
The proposition `VersalityTheorem` for arbitrary analytic deformations
is used only in a separate conditional result.

## Sentence index for the JDG source

[Sentences.tsv](Sentences.tsv) partitions the prose from the abstract through
the acknowledgements. Offsets are zero-based, half-open Unicode character
intervals of the original UTF-8 source. Lines are one-based and inclusive.
A displayed formula stays with its sentence. The preamble, headings,
structural commands, comments and bibliography entries are outside this index.
The tags describe the role of each reference.

| Tag | Meaning |
|---|---|
| T | Target statement or specialization, possibly covering several adjacent sentences |
| P | Step within a proof or a related argument. The method or generality can differ |
| D | Setup, definition, notation or hypothesis |
| A | External stratum input, required for dimensions at least two |
| R | Review separately, including claims about formalization or alternate formulations |
| H | Historical, editorial or navigational prose |

Run `python3 docs/check_sentences.py /path/to/Yau_JDG.tex` to verify the digest,
offsets and coverage. Without the private source, the checker tests index
structure and reference inclusion only. Run `lake build` followed by
`lake env lean Audit.lean` for the declarations and the project axiom audit.
Neither coverage nor name resolution certifies semantic equivalence.

See [proof details](SemanticAudit.md) for the revised arguments.

Specific points for review include the following.

* S024–025 use the positive rational weights established in the introduction.
  The analytic endpoint uses the Tjurina quotient, with Euler's identity
  supplying the identification with the Milnor quotient.
* S152–163 use a polynomial in the second block over convergent coefficients.
  The determinant argument only needs isolation on the punctured neighborhood.
* S213–217 use a projection and its kernel on the selected coordinate vectors.
  S246 proves equality to the spatial ideal itself.
* S254–285 distinguish the particular linear deformation from a general
  versality theorem. The AGV statement is a local equality of sets. The
  independent-radius version is equivalent by `stratumGerm_iff`.
* S320–327 use a general affine linear system over a field. The principal
  radical proof now uses `Block.radical_large`, including the coefficient
  extension to the fraction field of the light variables. Identity padding
  forces auxiliary variables outside the selected block to vanish.
  The previous point-evaluation proof remains as `Setup.radical_large`.
* S329–333 give the addition and inverse laws. S365–370 construct complex
  points as algebra maps and extend all polynomial relations to zero.
* S461–466 use the real-valued multiplicity from the Hilbert polynomial.
  The summation runs over minimal primes of the specified dimension.
