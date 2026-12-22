# Solvable-subgroup intersection in direct products

For a fixed tuple length $n$, say that $G$ has the intersection property if every $n$ solvable subgroups of $G$ can be conjugated to have trivial intersection. A direct product has this property if and only if each factor has it.

To prove the forward implication, embed a tuple in a single coordinate, choose conjugators in the product, then read them in that coordinate. To prove the reverse implication, project each solvable subgroup to each factor and choose conjugators there. An element in the common conjugated intersection has trivial projection to every factor. This works for solvable subgroups of the product that do not themselves decompose as products.

The file also proves that the intersection property forces every solvable normal subgroup to be trivial. Apply it to a constant tuple consisting of that subgroup. The general conjecture for a finite group with trivial solvable radical remains open. [Anagnostopoulou-Merkouri and Burness, Conjecture 1(iii)](https://arxiv.org/pdf/2405.15300v2) · [Related extension argument](https://github.com/lean4human/L4H-20261217-081340-89A8-TrivialIntersectionOfFiveConjugatedSolvableSubgroups/issues/3#issuecomment-7831886520)

From `lean/environment`, after preparing the pinned Mathlib dependencies, run these commands with Lean 4.35.0.

~~~sh
build=$(mktemp -d)
lake env lean --root=../targets/proposition --trust=0 -DwarningAsError=true -o "$build/Target.olean" ../targets/proposition/Target.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --trust=0 -DwarningAsError=true "$2"' sh \
  "$build" ../../research/five-conjugates-direct-products/ProductConjugates.lean
~~~

The two printed declarations depend on `propext`, `Classical.choice`, and `Quot.sound`.

## Sharing a conjugation coordinate

Fix the first conjugator to be the identity. Assign representatives of
nontrivial cyclic subgroups of the first subgroup to the remaining
coordinates. A single coordinate can exclude several representatives.
For each of them count the conjugators that would leave it inside the
subgroup at that coordinate. When the sum of these counts is less than
the group order, some conjugator excludes the entire batch. If each
nonidentity element of the first subgroup has one of the excluded
representatives among its powers, the common intersection is trivial.

For example, take the dihedral subgroup of order ten in $A_5$ generated
by $(0\,1\,2\,3\,4)$ and $(1\,4)(2\,3)$. Use point stabilizers at zero
for the next two coordinates. Each of the five involutions fixes one
point, so it has twelve bad conjugators. The five-cycle fixes none. One
coordinate can exclude four involutions together with the five-cycle
because their total is 48. The last involution uses the other
coordinate with count 12. Both totals are strictly below 60. The
assumptions of the criterion still need to be verified for arbitrary
tuples. [Earlier cyclic-subgroup criterion](https://github.com/lean4human/L4H-20261217-081340-89A8-TrivialIntersectionOfFiveConjugatedSolvableSubgroups/issues/3#issuecomment-7895997745)

Compile the frozen Target.lean before checking CoordinateCover.lean.
Both declarations passed Lean 4.35.0 at trust level zero with warnings
treated as errors. The original additions are shared under CC BY 4.0.

## Forcing a larger drop in the first intersection

Suppose the first subgroup contains an element whose power at the factorial of $m$
is nonidentity. The second subgroup has trivial normal core, so choose a conjugator
that excludes this power. If the resulting intersection had index at most $m$
in the first subgroup, the element's orbit on the coset of that intersection
would have positive length at most $m$. The length divides $m!$, so the power
would belong to the intersection. Hence the index is at least $m+1$.

The three remaining conjugators finish the argument when the first subgroup has
order strictly below $16(m+1)$. Each of them can at least halve any remaining
nontrivial intersection because the corresponding subgroup has trivial normal
core. This extends the earlier bound below 32 for specific first subgroups.
Taking $m=2$ gives a bound below 48 when the first subgroup contains an element
with nonidentity square. Taking $m=3$ gives a bound below 64 when a sixth power
is nonidentity. The general five-subgroup conjecture remains open.
[Earlier greedy criterion](https://github.com/lean4human/L4H-20261217-081340-89A8-TrivialIntersectionOfFiveConjugatedSolvableSubgroups/issues/2#issuecomment-7802481993)

Run the Lean command above with `PowerIntersection.lean` in place of
`ProductConjugates.lean`. Both declarations passed Lean 4.35.0 at trust level
zero with warnings treated as errors.

Run `python3 research/five-conjugates-direct-products/check-alternating-six.py`
from the repository root for a direct test. In the alternating group on six
points, the stabilizer of the partition into two triples has order 36. The
script enumerates all 360 conjugators with the same subgroup in the first two
positions. It observes 324 intersections of size four and 36 of size 36. All
324 conjugators that exclude the square of the chosen three-cycle leave an
intersection of size four. The first is `(0, 1, 3, 2, 5, 4)` in image notation.
