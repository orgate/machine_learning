# Theorem coverage

The tables identify the formal statements corresponding to the manuscript. Names in the Mathlib table are in the BooleanMinors namespace. See the [proof guide](anc/README.md) for the model conventions and the alternative graph proofs.

| Manuscript result | Lean entry points | Scope |
|---|---|---|
| Boolean coordinate ring | [readB_bijective and quotient_poly](anc/advanced/BooleanRing.lean) | Evaluation identifies the quotient by the Boolean relations with binary functions. Squarefree monomial lists give the evaluation convention. |
| Proposition 2.1 | [principal_kernel and principal_ok](anc/advanced/Selectors.lean) | The common kernel characterizes vanishing. The padded solution is feasible. The dual row-span conclusion follows by ordinary linear algebra. |
| Lemma 2.2 | [jacobi](anc/advanced/Jacobi.lean), [cut_change](anc/advanced/Toggle.lean), [moment_toggle](anc/advanced/Deletion.lean), [inverse_piece](anc/advanced/Inverse.lean) | Characteristic-two Jacobi and single-toggle recurrences. Iteration is used in the representation proof. |
| Theorem 3.1 | [order_bound](anc/advanced/Expansion.lean), [uniform](anc/advanced/Deletion.lean), [selector_inverse](anc/advanced/Inverse.lean), [quotient_representation and quotient_selector](anc/advanced/Unified.lean) | One coefficient rule for all supports and toggles. Deleted rows and columns have equal size at most twice the degree bound. |
| Theorem 4.1 | [full_product](anc/advanced/Blocks4.lean), [sharp_matrix](anc/advanced/Sharp.lean), [sharp_witness](anc/advanced/Selectors.lean) | The explicit block family gives a degree-d monomial outside every smaller-order inverse-minor span. |
| Proposition 5.1 | [quadratic](anc/advanced/Quadratic.lean), [quadratic_dimension](anc/advanced/Dimension.lean), [moment_rank](anc/advanced/MomentRank.lean) | For simple graphs, the cut description gives the dimension and degree-two moment rank. |
| Theorem 5.2 | [global_lift](anc/advanced/Global.lean), [forms_static](anc/advanced/Static.lean), [subdivision](anc/advanced/Subdivision.lean), [quotient_subdivision](anc/advanced/Unified.lean) | Both directions of static cubic completeness, including the multiplier degree restriction. |
| Theorem 5.3 | [exclusion and matching_sharp](anc/advanced/Support.lean) | Every nonzero restriction has a witness excluding at most twice the degree bound. Matchings attain the bound. |
| Corollary 6.3 | [lc_gen_pull, lc_static_iff, lc_gap, lc_complete and lc_orbit](anc/advanced/LocalComplement.lean) | Generator equality on the whole cube, degree preservation, quotient equivalence and invariance of dimension and completeness for arbitrary sequences. |

## Separate finite certificate

For Theorem 6.2, the standard-library suite checks the Möbius ladder in a finite mask representation. See [Kernel](anc/Kernel.lean), [Bridge](anc/Bridge.lean) and [Moments](anc/Moments.lean). The semantic and static dimensions are independently checked by Python. The correspondence of this finite model with all definitions in the Mathlib development has not been formalized.

## Boundaries

The manuscript also uses conventional arguments for general selector existence, the all-orders row-span corollary, the symmetric specialization, the generating-polynomial identity, algorithmic estimates and the general subcubic witness lemma. The entire paper is not formally verified.

The audits check the [standard-library inventory](anc/declarations.txt) and [Mathlib inventory](anc/advanced-names.txt) separately. They allow only propext, Classical.choice and Quot.sound in transitive axiom reports. A successful audit validates the listed statements under their hypotheses. Literature priority and the match between a statement and the surrounding prose require separate review.
