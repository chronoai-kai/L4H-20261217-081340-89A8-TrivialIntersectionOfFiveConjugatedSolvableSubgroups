# Solvable-subgroup intersection in direct products

For a fixed tuple length $n$, say that $G$ has the intersection property if every $n$ solvable subgroups of $G$ can be conjugated to have trivial intersection. A direct product has this property if and only if each factor has it.

To prove the forward implication, embed a tuple in a single coordinate, choose conjugators in the product, then read them in that coordinate. To prove the reverse implication, project each solvable subgroup to each factor and choose conjugators there. An element in the common conjugated intersection has trivial projection to every factor. This works for solvable subgroups of the product that do not themselves decompose as products.

The file also proves that the intersection property forces every solvable normal subgroup to be trivial. Apply it to a constant tuple consisting of that subgroup. The general conjecture for a finite group with trivial solvable radical remains open. [Burness and Huang, Conjecture 1(iii)](https://arxiv.org/pdf/2405.15300v2) · [Related extension argument](https://github.com/lean4human/L4H-20261217-081340-89A8-TrivialIntersectionOfFiveConjugatedSolvableSubgroups/issues/3#issuecomment-7831886520)

From `lean/environment`, after preparing the pinned Mathlib dependencies, run these commands with Lean 4.35.0.

~~~sh
build=$(mktemp -d)
lake env lean --root=../targets/proposition --trust=0 -DwarningAsError=true -o "$build/Target.olean" ../targets/proposition/Target.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --trust=0 -DwarningAsError=true "$2"' sh \
  "$build" ../../research/five-conjugates-direct-products/ProductConjugates.lean
~~~

The two printed declarations depend on `propext`, `Classical.choice`, and `Quot.sound`.
