# Concordia

Five classical arithmetic statements, assembled as one checked Lean theorem:

1. constructive multi-modulus Chinese remainder reconstruction with a bounded
   representative and uniqueness modulo the product;
2. finite integer Hensel lifting of a simple root through every prime power,
   with uniqueness in the original residue class;
3. cyclicity of the nonzero multiplicative body of every finite field;
4. Euler's criterion;
5. Gauss quadratic reciprocity.

The final theorem is:

```lean
Concordia.concordia :
  CRTClaim ∧ HenselClaim ∧ CyclicClaim ∧ EulerClaim ∧ ReciprocityClaim
```

The four direct transport proofs live in `Concordia/Organs.lean`. The finite
Hensel proof lives in `Concordia/HenselFinite.lean`: one correction digit lifts
the root from `p^k` to `p^(k+1)`, and the same first-order Taylor congruence
proves uniqueness.

## Build

```sh
lake update
lake build
```

Pinned environment:

- Lean `v4.36.0`
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

The release build completes without warnings. `#print axioms
Concordia.concordia` reports only Mathlib's standard foundations:
`propext`, `Classical.choice`, and `Quot.sound`.

## Provenance

Concordia is a target-shaped assembly of classical results and Mathlib
authorities. The finite integer Hensel induction and the exact conjunction
interface are included here as reusable Lean source. Mathematical names are
descriptive; correctness is carried by the checked theorem types.

## License

Apache License 2.0. See `LICENSE`.

