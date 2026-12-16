# Finite Field Roots as Cosets

A formalization in Lean 4 and Mathlib of a root-counting theorem
over finite fields using group-theoretic arguments.

## Theorem

Let K be a finite field, r a prime dividing |K| − 1,
and a ∈ Kˣ.

Then the polynomial Xʳ − a has either zero or exactly
r distinct roots in K.

## Proof Strategy

- Construct a cyclic subgroup of order r in Kˣ.
- Given one root, multiply it by elements of this subgroup.
- Establish the lower bound through an injective map.
- Establish the upper bound using the polynomial degree.
- Conclude equality by antisymmetry.

## Environment

- Lean 4.36.0
- Mathlib v4.36.0

## Build

With Elan installed, run:

```bash
lake exe cache get
lake build
```

## Source

`FiniteFieldRoots.lean` — theorem statement and formal proof.
